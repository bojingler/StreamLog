/-
StreamLog v0.13, §4: two states that differ in one task only, where the two tasks have the
same free names and the same binders ("the three designated tasks have the same free names,
so the same channels are closed and abandoned on all sides", the paragraph of v0.13 before
§4.1).

`S.put i t` is `S` with the task `i` replaced by `t`. If `S.T i = some t₀` and `t` has the
free names and the binders of `t₀`:

* `reach`, the occurring names, the closed, abandoned and plainly abandoned channels, the
  groups with members and the doomed tasks are the same (`reach_put`, `closed_put`, …), so
  settling commutes with the replacement (`settle_put`);
* a step of every other task is a step of the other state, with the same label, and the two
  results differ in the task `i` only, which neither step touches (`TStep13.transport`).

A state is *settled* (§3.1) when no group is without members and no abandoned channel holds a
message. `Good13 P S` says that `S` is well-typed and settled; every state of an execution from
an initial state is. Settling is the identity there (`Good13.settle_eq`), and a step keeps it
(`Good13.step`).
-/
import StreamLog.Equiv13
import StreamLog.Theorem3v13

namespace StreamLog

/-- `S` with the task `i` replaced by `t`. -/
def State13.put (S : State13) (i : Ident) (t : Task) : State13 :=
  { S with T := setAt S.T i (some t) }

section Put

variable {S : State13} {i : Ident} {t t' t₀ : Task}

theorem put_T_same : (S.put i t).T i = some t := setAt_same _ _ _

theorem put_T_other {j : Ident} (h : j ≠ i) : (S.put i t).T j = S.T j := setAt_other _ _ h

theorem put_put : (S.put i t).put i t' = S.put i t' := by
  simp only [State13.put, setAt_setAt]

theorem put_self (h : S.T i = some t) : S.put i t = S := by
  have e : setAt S.T i (some t) = S.T := by
    funext k
    by_cases hk : k = i
    · subst hk; rw [setAt_same, h]
    · rw [setAt_other _ _ hk]
  simp only [State13.put, e]

/-- `S` is the other state with its own task put back. -/
theorem put_back (h : S.T i = some t₀) : (S.put i t).put i t₀ = S := by
  rw [put_put, put_self h]

theorem reach_put_of (hi : S.T i = some t₀) (hfn : ∀ n, n ∈ t₀.proc.fn → n ∈ t.proc.fn)
    {n : Name} (h : Reach S n) : Reach (S.put i t) n := by
  induction h with
  | @proc j tj n hT hn =>
    by_cases hj : j = i
    · subst hj
      rw [hi] at hT
      cases hT
      exact .proc (i := j) put_T_same (hfn n hn)
    · exact .proc (i := j) ((put_T_other hj).trans hT) hn
  | fut _ hΦ hn ih => exact .fut ih hΦ hn
  | msgC _ hM hm hn ih => exact .msgC ih hM hm hn
  | msgM _ hM he hm hn ih => exact .msgM ih hM he hm hn

theorem reach_put (hi : S.T i = some t₀) (hfn : t.proc.fn = t₀.proc.fn) :
    Reach (S.put i t) = Reach S := by
  funext n
  refine propext ⟨fun h => ?_, reach_put_of hi (fun n hn => hfn ▸ hn)⟩
  have h' := reach_put_of (S := S.put i t) (t := t₀) put_T_same (fun n hn => hfn ▸ hn) h
  rwa [put_back hi] at h'

theorem occurs_put_of (hi : S.T i = some t₀) (hfn : ∀ n, n ∈ t₀.proc.fn → n ∈ t.proc.fn)
    {n : Name} (h : Occurs S n) : Occurs (S.put i t) n := by
  cases h with
  | @proc j tj n hT hn =>
    by_cases hj : j = i
    · subst hj
      rw [hi] at hT
      cases hT
      exact .proc (i := j) put_T_same (hfn n hn)
    · exact .proc (i := j) ((put_T_other hj).trans hT) hn
  | fut hΦ hn => exact .fut hΦ hn
  | msg hM hm hn => exact .msg hM hm hn

theorem occurs_put (hi : S.T i = some t₀) (hfn : t.proc.fn = t₀.proc.fn) :
    Occurs (S.put i t) = Occurs S := by
  funext n
  refine propext ⟨fun h => ?_, occurs_put_of hi (fun n hn => hfn ▸ hn)⟩
  have h' := occurs_put_of (S := S.put i t) (t := t₀) put_T_same (fun n hn => hfn ▸ hn) h
  rwa [put_back hi] at h'

theorem closed_put (hi : S.T i = some t₀) (hfn : t.proc.fn = t₀.proc.fn) :
    Closed (S.put i t) = Closed S := by
  funext c
  simp only [Closed, reach_put hi hfn]
  rfl

theorem abandoned_put (hi : S.T i = some t₀) (hfn : t.proc.fn = t₀.proc.fn) :
    Abandoned (S.put i t) = Abandoned S := by
  funext c
  simp only [Abandoned, reach_put hi hfn]
  rfl

theorem plainlyAbandoned_put (hi : S.T i = some t₀) (hfn : t.proc.fn = t₀.proc.fn) :
    PlainlyAbandoned (S.put i t) = PlainlyAbandoned S := by
  funext c
  simp only [PlainlyAbandoned, occurs_put hi hfn]
  rfl

theorem anc_put {g h : GName} : Anc (S.put i t) g h ↔ Anc S g h :=
  ⟨fun ha => ha.congr' rfl, fun ha => ha.congr' rfl⟩

theorem hasMember_put (hi : S.T i = some t₀) : HasMember (S.put i t) = HasMember S := by
  funext h
  apply propext
  constructor
  · rintro ⟨j, tj, g, hT, hg, ha⟩
    by_cases hj : j = i
    · subst hj; exact ⟨j, t₀, g, hi, hg, anc_put.1 ha⟩
    · exact ⟨j, tj, g, (put_T_other hj).symm.trans hT, hg, anc_put.1 ha⟩
  · rintro ⟨j, tj, g, hT, hg, ha⟩
    by_cases hj : j = i
    · subst hj; exact ⟨j, t, g, put_T_same, hg, anc_put.2 ha⟩
    · exact ⟨j, tj, g, (put_T_other hj).trans hT, hg, anc_put.2 ha⟩

theorem doomed_put {j : Ident} : Doomed (S.put i t) j ↔ Doomed S j := Iff.rfl

theorem others_put {j : Ident} (hi : S.T i = some t₀) (hbn : t.proc.bn = t₀.proc.bn) :
    Others13 (S.put i t) j = Others13 S j := by
  funext c
  apply propext
  constructor
  · rintro ⟨k, tk, hk, hT, hc⟩
    by_cases hki : k = i
    · subst hki
      rw [put_T_same] at hT
      cases hT
      exact ⟨k, t₀, hk, hi, hbn ▸ hc⟩
    · exact ⟨k, tk, hk, (put_T_other hki).symm.trans hT, hc⟩
  · rintro ⟨k, tk, hk, hT, hc⟩
    by_cases hki : k = i
    · subst hki
      rw [hi] at hT
      cases hT
      exact ⟨k, t, hk, put_T_same, hbn.symm ▸ hc⟩
    · exact ⟨k, tk, hk, (put_T_other hki).trans hT, hc⟩

/-- The binders the task `i` itself sees do not depend on its own process. -/
theorem others_put_self : Others13 (S.put i t) i = Others13 S i := by
  funext c
  apply propext
  constructor
  · rintro ⟨k, tk, hk, hT, hc⟩
    exact ⟨k, tk, hk, (put_T_other hk).symm.trans hT, hc⟩
  · rintro ⟨k, tk, hk, hT, hc⟩
    exact ⟨k, tk, hk, (put_T_other hk).trans hT, hc⟩

open Classical in
/-- `markG` with the groups below `g` as a parameter. -/
private noncomputable def markGWith (S : State13) (g : GName) (e : Err) (below : GName → Prop) :
    GName → Option GEntry :=
  fun h => (S.G h).map (fun ge =>
    if h = g then { ge with mark := some e }
    else if below h ∧ ge.mark = none then { ge with mark := some .aborted }
    else ge)

theorem markG_put {g : GName} {e : Err} : markG (S.put i t) g e = markG S g e := by
  have h : (fun h' => Anc (S.put i t) h' g) = fun h' => Anc S h' g :=
    funext fun _ => propext anc_put
  show markGWith (S.put i t) g e (fun h' => Anc (S.put i t) h' g) =
    markGWith S g e (fun h' => Anc S h' g)
  rw [h]
  rfl

end Put

/-! ### Settling commutes with the replacement -/

open Classical in
/-- `settle` with the groups that have members and the abandoned channels as parameters. -/
noncomputable def settleWith (S : State13) (HM : GName → Prop) (Ab : Name → Prop) : State13 where
  Φ := fun φ =>
    if h : ∃ g ge, S.G g = some ge ∧ ge.cap = φ ∧ ¬ HM g then
      some (.val (outcomeOf (Classical.choose (Classical.choose_spec h)).mark))
    else if ∃ c mb m, S.M c = some mb ∧ Ab c ∧ m ∈ mb.q ∧ φ ∈ m.caps then
      some (.err .dropped)
    else S.Φ φ
  M := fun c => (S.M c).map (fun mb => if Ab c then { mb with q := [] } else mb)
  T := S.T
  G := fun g => if HM g then S.G g else none
  grp := S.grp

theorem settle_eq_with (S : State13) : settle S = settleWith S (HasMember S) (Abandoned S) := rfl

/-- Settling commutes with the replacement of a task by one with the same free names. -/
theorem settle_put {S : State13} {i : Ident} {t t₀ : Task} (hi : S.T i = some t₀)
    (hfn : t.proc.fn = t₀.proc.fn) : settle (S.put i t) = (settle S).put i t := by
  rw [settle_eq_with, settle_eq_with, hasMember_put hi, abandoned_put hi hfn]
  rfl

/-- A change of the status alone. -/
theorem settle_status {S : State13} {i : Ident} {H : Proc} {st st' : Status}
    (hi : S.T i = some ⟨H, st⟩) : settle (S.put i ⟨H, st'⟩) = (settle S).put i ⟨H, st'⟩ :=
  settle_put (t := ⟨H, st'⟩) hi rfl

/-! ### The steps of the other tasks -/

section Transport

variable {P : Program}

/-- A rule that rewrites one task reads of the state its stores, and which channels are
closed, abandoned and plainly abandoned. -/
theorem LStep13.congr {S S' : State13} {others : Name → Prop} {t : Task} {ℓ : Label13}
    {Φ' : FStore} {M' : Name → Option MBox} {t' : Task} (hΦ : S'.Φ = S.Φ) (hM : S'.M = S.M)
    (hcl : Closed S' = Closed S) (hab : Abandoned S' = Abandoned S)
    (hpa : PlainlyAbandoned S' = PlainlyAbandoned S) (h : LStep13 P S others t ℓ Φ' M' t') :
    LStep13 P S' others t ℓ Φ' M' t' := by
  have hun : ∀ n, Unalloc13 P S' n = Unalloc13 P S n := fun n => by
    simp only [Unalloc13, State13.IsEnd, hΦ, hM]
  cases h with
  | newc h₁ h₂ => rw [← hΦ, ← hM]; exact .newc (by rw [hun]; exact h₁) h₂
  | newce h₁ h₂ h₃ d₁ d₂ d₃ o₁ o₂ o₃ =>
    rw [← hΦ, ← hM]
    exact .newce (by rw [hun]; exact h₁) (by rw [hun]; exact h₂) (by rw [hun]; exact h₃)
      d₁ d₂ d₃ o₁ o₂ o₃
  | newf h₁ h₂ => rw [← hΦ, ← hM]; exact .newf (by rw [hun]; exact h₁) h₂
  | ex h₁ h₂ => rw [← hΦ, ← hM]; exact .ex h₁ h₂
  | unify h₁ => rw [← hΦ, ← hM]; exact .unify h₁
  | send hv hc hp hr hn h₀ hw =>
    rw [← hΦ, ← hM]
    exact .send hv (by rw [hM]; exact hc) hp hr (by rw [hpa]; exact hn) h₀ hw
  | sendBlk hv hc hb hr hn =>
    rw [← hΦ, ← hM]; exact .sendBlk hv (by rw [hM]; exact hc) hb hr (by rw [hab]; exact hn)
  | out hv hx h₀ => rw [← hΦ, ← hM]; exact .out hv hx h₀
  | recv hv hc hp hq => rw [← hΦ, ← hM]; exact .recv hv (by rw [hM]; exact hc) hp hq
  | recvEmpty hv hc hb hq hn =>
    rw [← hΦ, ← hM]; exact .recvEmpty hv (by rw [hM]; exact hc) hb hq (by rw [hcl]; exact hn)
  | inp hv hx ht => rw [← hΦ, ← hM]; exact .inp hv hx ht
  | onRecv hc hp hq => rw [← hΦ, ← hM]; exact .onRecv (by rw [hM]; exact hc) hp hq
  | onEmpty hc hb hq hn =>
    rw [← hΦ, ← hM]; exact .onEmpty (by rw [hM]; exact hc) hb hq (by rw [hcl]; exact hn)
  | onEnd hc hb hq hn hm =>
    rw [← hΦ, ← hM]; exact .onEnd (by rw [hM]; exact hc) hb hq (by rw [hcl]; exact hn) hm
  | onIn hx ht => rw [← hΦ, ← hM]; exact .onIn hx ht
  | bind h₁ h₂ => rw [← hΦ, ← hM]; exact .bind (by rw [hΦ]; exact h₁) h₂
  | waitReady h₁ => rw [← hΦ, ← hM]; exact .waitReady (by rw [hΦ]; exact h₁)
  | waitSusp h₁ => rw [← hΦ, ← hM]; exact .waitSusp (by rw [hΦ]; exact h₁)
  | wakeF h₁ h₂ => rw [← hΦ, ← hM]; exact .wakeF (by rw [hΦ]; exact h₁) h₂
  | wakeC h₁ h₂ => rw [← hΦ, ← hM]; exact .wakeC (by rw [hM]; exact h₁) (by rw [hcl]; exact h₂)
  | wakeB h₁ h₂ => rw [← hΦ, ← hM]; exact .wakeB (by rw [hM]; exact h₁) (by rw [hab]; exact h₂)
  | proc h₁ h₂ h₃ =>
    rw [← hΦ, ← hM]; exact .proc h₁ h₂ (fun c hc => by rw [hun]; exact h₃ c hc)
  | query h₁ => rw [← hΦ, ← hM]; exact .query h₁
  | search h₁ h₂ => rw [← hΦ, ← hM]; exact .search h₁ h₂
  | onceYes h₁ => rw [← hΦ, ← hM]; exact .onceYes h₁
  | ifYes h₁ => rw [← hΦ, ← hM]; exact .ifYes h₁
  | ifNo => rw [← hΦ, ← hM]; exact .ifNo
  | allAns h₁ => rw [← hΦ, ← hM]; exact .allAns h₁
  | allDone h₁ h₂ => rw [← hΦ, ← hM]; exact .allDone h₁ h₂
  | bulkAll h₁ h₂ h₃ => rw [← hΦ, ← hM]; exact .bulkAll h₁ h₂ h₃

/-- As `LStep13.congr`, for the raising rules. -/
theorem Raises13.congr {S S' : State13} {t : Task} {e : Err} (hΦ : S'.Φ = S.Φ) (hM : S'.M = S.M)
    (hcl : Closed S' = Closed S) (hab : Abandoned S' = Abandoned S) (h : Raises13 P S t e) :
    Raises13 P S' t e := by
  cases h with
  | unifyFail h₁ => exact .unifyFail h₁
  | waitErr h₁ => exact .waitErr (by rw [hΦ]; exact h₁)
  | onceNo => exact .onceNo
  | allFail h₁ h₂ => exact .allFail h₁ h₂
  | bulkFail h₁ h₂ h₃ => exact .bulkFail h₁ h₂ h₃
  | sendGone hv hc hb ha => exact .sendGone hv (by rw [hM]; exact hc) hb (by rw [hab]; exact ha)
  | recvEnd hv hc hb hq hn hm =>
    exact .recvEnd hv (by rw [hM]; exact hc) hb hq (by rw [hcl]; exact hn) hm
  | recvEndErr hv hc hb hq hn hm =>
    exact .recvEndErr hv (by rw [hM]; exact hc) hb hq (by rw [hcl]; exact hn) hm
  | onErr hc hb hq hn hm => exact .onErr (by rw [hM]; exact hc) hb hq (by rw [hcl]; exact hn) hm

theorem setAt_comm {α : Type} {f : Nat → Option α} {n k : Nat} (h : n ≠ k) (a b : Option α) :
    setAt (setAt f n a) k b = setAt (setAt f k b) n a := by
  funext j
  by_cases h₁ : j = k
  · subst h₁; rw [setAt_same, setAt_other _ _ (fun e => h e.symm), setAt_same]
  · by_cases h₂ : j = n
    · subst h₂; rw [setAt_other _ _ h₁, setAt_same, setAt_same]
    · rw [setAt_other _ _ h₁, setAt_other _ _ h₂, setAt_other _ _ h₂, setAt_other _ _ h₁]

/-- A step of a task other than `i` is a step of every state that differs in the task `i`
only, where that task has the same free names and binders; the results differ in the task `i`
only, which the step has not touched. Before settling. -/
theorem Rule13.transport {S S₁ : State13} {i a : Ident} {ℓ : Label13} {t t₀ : Task}
    (h : Rule13 P S ℓ a S₁) (ha : a ≠ i) (hi : S.T i = some t₀)
    (hfn : t.proc.fn = t₀.proc.fn) (hbn : t.proc.bn = t₀.proc.bn) :
    Rule13 P (S.put i t) ℓ a (S₁.put i t) ∧ S₁.T i = some t₀ ∧ S₁.grp i = S.grp i := by
  have hia : i ≠ a := fun e => ha e.symm
  have hne : ∀ j, S.T j = none → j ≠ i := fun j hj e => by subst e; rw [hi] at hj; cases hj
  have hTa : ∀ {o}, S.T a = o → (S.put i t).T a = o := fun h => (put_T_other ha).trans h
  have hTn : ∀ {j}, S.T j = none → (S.put i t).T j = none := fun h =>
    (put_T_other (hne _ h)).trans h
  have hcl := closed_put (S := S) hi hfn
  have hab := abandoned_put (S := S) hi hfn
  have hpa := plainlyAbandoned_put (S := S) hi hfn
  cases h with
  | «local» hT hd hl =>
    refine ⟨?_, (setAt_other _ _ hia).trans hi, rfl⟩
    have h' := Rule13.local (P := P) (S := S.put i t) (hTa hT) hd
      (by rw [others_put hi hbn]; exact LStep13.congr (S := S) (S' := S.put i t) rfl rfl hcl hab hpa hl)
    simpa only [State13.put, setAt_comm hia] using h'
  | done hT hd =>
    refine ⟨?_, (setAt_other _ _ hia).trans hi, rfl⟩
    have h' := Rule13.done (P := P) (S := S.put i t) (hTa hT) hd
    simpa only [State13.put, setAt_comm hia] using h'
  | par hT hd hj hk hjk =>
    refine ⟨?_, ?_, ?_⟩
    · have h' := Rule13.par (P := P) (S := S.put i t) (hTa hT) hd (hTn hj) (hTn hk) hjk
      simpa only [State13.put, setAt_comm hia, setAt_comm (fun e => hne _ hj e.symm),
        setAt_comm (fun e => hne _ hk e.symm)] using h'
    · exact (setAt_other _ _ (fun e => hne _ hk e.symm)).trans
        ((setAt_other _ _ (fun e => hne _ hj e.symm)).trans ((setAt_other _ _ hia).trans hi))
    · exact (setAt_other _ _ (fun e => hne _ hk e.symm)).trans
        (setAt_other _ _ (fun e => hne _ hj e.symm))
  | spawn hT hd hj =>
    refine ⟨?_, ?_, setAt_other _ _ (fun e => hne _ hj e.symm)⟩
    · have h' := Rule13.spawn (P := P) (S := S.put i t) (hTa hT) hd (hTn hj)
      simpa only [State13.put, setAt_comm hia, setAt_comm (fun e => hne _ hj e.symm)] using h'
    · exact (setAt_other _ _ (fun e => hne _ hj e.symm)).trans ((setAt_other _ _ hia).trans hi)
  | group hT hd hj hG =>
    refine ⟨?_, ?_, setAt_other _ _ (fun e => hne _ hj e.symm)⟩
    · have h' := Rule13.group (P := P) (S := S.put i t) (hTa hT) hd (hTn hj) hG
      simpa only [State13.put, setAt_comm hia, setAt_comm (fun e => hne _ hj e.symm)] using h'
    · exact (setAt_other _ _ (fun e => hne _ hj e.symm)).trans ((setAt_other _ _ hia).trans hi)
  | error hT hd hr hg =>
    refine ⟨?_, (setAt_other _ _ hia).trans hi, rfl⟩
    have h' := Rule13.error (P := P) (S := S.put i t) (hTa hT) hd
      (Raises13.congr (S := S) (S' := S.put i t) rfl rfl hcl hab hr) hg
    simpa only [State13.put, setAt_comm hia] using h'
  | caught hT hd hr hg =>
    refine ⟨?_, (setAt_other _ _ hia).trans hi, rfl⟩
    have h' := Rule13.caught (P := P) (S := S.put i t) (hTa hT) hd
      (Raises13.congr (S := S) (S' := S.put i t) rfl rfl hcl hab hr) hg
    rw [markG_put] at h'
    simpa only [State13.put, setAt_comm hia] using h'
  | wakeDoomed hT hs hd =>
    refine ⟨?_, (setAt_other _ _ hia).trans hi, rfl⟩
    have h' := Rule13.wakeDoomed (P := P) (S := S.put i t) (hTa hT) hs hd
    simpa only [State13.put, setAt_comm hia] using h'
  | kill hT hs hd =>
    refine ⟨?_, (setAt_other _ _ hia).trans hi, rfl⟩
    have h' := Rule13.kill (P := P) (S := S.put i t) (hTa hT) hs hd
    simpa only [State13.put, setAt_comm hia] using h'

/-- `Rule13.transport` for the steps of §4, a rule followed by settling. -/
theorem TStep13.transport {S S₁ : State13} {i a : Ident} {ℓ : Label13} {t t₀ : Task}
    (h : TStep13 P S ℓ a S₁) (ha : a ≠ i) (hi : S.T i = some t₀)
    (hfn : t.proc.fn = t₀.proc.fn) (hbn : t.proc.bn = t₀.proc.bn) :
    TStep13 P (S.put i t) ℓ a (S₁.put i t) ∧ S₁.T i = some t₀ ∧ S₁.grp i = S.grp i := by
  obtain ⟨S'', hr, rfl⟩ := h
  obtain ⟨hr', hT, hg⟩ := hr.transport ha hi hfn hbn
  exact ⟨⟨_, hr', (settle_put hT hfn).symm⟩, hT, hg⟩

end Transport

/-! ### Settled states -/

section Good

variable {P : Program}

/-- `S` is well-typed (§4.1) and settled (§3.1): no group is without members (part of
`Δ ⊢ S`) and no abandoned channel holds a message. Every state that an execution from a
well-typed settled state reaches is (`Good13.step`). -/
def Good13 (P : Program) (S : State13) : Prop := (∃ Δ, WT13 P Δ S) ∧ S.Settled

open Classical in
/-- Settling is the identity on a settled state. -/
theorem settle_eq_self {S : State13} (hG : ∀ g ge, S.G g = some ge → HasMember S g)
    (hs : S.Settled) : settle S = S := by
  have hΦ : (settle S).Φ = S.Φ := by
    funext φ
    refine settle_Φ_keep ?_ ?_
    · rintro ⟨g, ge, h₁, _, h₃⟩; exact h₃ (hG g ge h₁)
    · rintro ⟨c, mb, m, hc, ha, hm, _⟩
      rw [hs c mb hc ha] at hm
      exact absurd hm List.not_mem_nil
  have hM : (settle S).M = S.M := by
    funext c
    cases hc : S.M c with
    | none => exact settle_M_none.2 hc
    | some mb =>
      rw [settle_M_eq, hc]
      show some (if Abandoned S c then { mb with q := [] } else mb) = some mb
      split
      · rename_i ha
        have hq := hs c mb hc ha
        obtain ⟨q, κ, mk, ends⟩ := mb
        cases (show q = [] from hq)
        rfl
      · rfl
  have hG' : (settle S).G = S.G := by
    funext g
    rw [settle_G]
    split
    · rfl
    · rename_i hm
      cases hg : S.G g with
      | none => rfl
      | some ge => exact absurd (hG g ge hg) hm
  show (⟨(settle S).Φ, (settle S).M, S.T, (settle S).G, S.grp⟩ : State13) = S
  rw [hΦ, hM, hG']

theorem Good13.settle_eq {S : State13} (h : Good13 P S) : settle S = S := by
  obtain ⟨⟨_, _, hw⟩, hs⟩ := h
  exact settle_eq_self hw.grpMember hs

/-- A step keeps a state well-typed and settled (Theorem 1, and settling ends the step). -/
theorem Good13.step (hP : P.Ok) (hout : P.OutcomesTyped) {S S' : State13} (h : Good13 P S)
    {ℓ : Label13} {a : Ident} (hs : TStep13 P S ℓ a S') : Good13 P S' := by
  obtain ⟨⟨_, _, hw⟩, _⟩ := h
  obtain ⟨Δ', _, h'⟩ := theorem1_13 hP hout hw hs
  exact ⟨⟨Δ', h'⟩, tstep13_settled hP hw.toWTW13U hs⟩

/-- A change of the status alone keeps a state settled. -/
theorem settled_put {S : State13} {i : Ident} {t t₀ : Task} (hi : S.T i = some t₀)
    (hfn : t.proc.fn = t₀.proc.fn) (h : S.Settled) : (S.put i t).Settled := by
  intro c mb hc ha
  rw [abandoned_put hi hfn] at ha
  exact h c mb hc ha

end Good

end StreamLog
