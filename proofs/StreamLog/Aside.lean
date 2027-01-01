/-
StreamLog v0.13.14, §3.1, §3.3: **what the rules ask of a state beside the task, and what an error does to it**, as functions.

Whether a name is free to be allocated (`unallocF`), which names the other tasks bind (`othersF`), and the marks and poisoned
futures of R-ERROR (`poisonF`, `markMF`, `markGF`).
-/
import StreamLog.Finite

namespace StreamLog

/-! ### Names that may be allocated -/

/-- `n` is no future, no channel, no end, and not in `Ext`. -/
def FState.unallocF (P : Program) (S : FState) (n : Name) : Bool :=
  (S.Φ.lookup n).isNone && (S.M.lookup n).isNone && (P.D.ext n).isNone &&
    (S.M.map Prod.fst).all (fun c =>
      match S.M.lookup c with
      | some mb => match mb.ends with | some (cp, cm) => decide (n ≠ cp ∧ n ≠ cm) | none => true
      | none => true)

theorem FState.unallocF_sound {P : Program} {S : FState} {n : Name} (h : S.unallocF P n = true) :
    Unalloc13 P S.den n := by
  simp only [FState.unallocF, Bool.and_eq_true, Option.isNone_iff_eq_none, List.all_eq_true] at h
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := h
  refine ⟨h₁, h₂, ?_, h₃⟩
  rintro ⟨c, mb, hmb, cp, cm, he, hn⟩
  have hmb' : S.M.lookup c = some mb := hmb
  have := h₄ c (key_of_lookup hmb')
  rw [hmb'] at this
  simp only [he, decide_eq_true_eq] at this
  rcases hn with hn | hn
  · exact this.1 hn
  · exact this.2 hn

/-- The `ν`-binders of the tasks other than `i`. -/
def FState.othersF (S : FState) (i : Ident) : List Name :=
  (S.T.map Prod.fst).flatMap (fun j =>
    if j = i then [] else match S.T.lookup j with | some t => t.proc.bn | none => [])

theorem FState.othersF_iff (S : FState) (i : Ident) (c : Name) :
    c ∈ S.othersF i ↔ Others13 S.den i c := by
  unfold FState.othersF Others13
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨j, _, h⟩
    split at h
    · cases h
    · rename_i hj
      split at h
      · rename_i t ht; exact ⟨j, t, hj, ht, h⟩
      · cases h
  · rintro ⟨j, t, hj, ht, h⟩
    have ht' : S.T.lookup j = some t := ht
    exact ⟨j, key_of_lookup ht', by rw [ite_eq_right hj, ht']; exact h⟩

/-! ### Errors -/

/-- The futures whose write capabilities the process holds. -/
def Proc.futCaps (Q : Proc) : List Name :=
  Q.fcaps.filterMap (fun w => match w with | .fut φ => some φ | .pvar _ => none)

theorem Proc.mem_futCaps {Q : Proc} {φ : Name} : φ ∈ Q.futCaps ↔ Cap.fut φ ∈ Q.fcaps := by
  unfold Proc.futCaps
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨w, hw, h⟩
    cases w with
    | fut ψ => cases h; exact hw
    | pvar _ => cases h
  · exact fun h => ⟨_, h, rfl⟩

/-- (R-ERROR) on the futures. -/
def FState.poisonF (S : FState) (Q : Proc) (e : Err) : List (Name × FutVal) :=
  Q.futCaps.map (fun φ => (φ, FutVal.err e)) ++ S.Φ

theorem FState.poisonF_den (S : FState) (Q : Proc) (e : Err) :
    (fun φ => (S.poisonF Q e).lookup φ) = poison S.den.Φ Q e := by
  funext φ
  unfold FState.poisonF poison
  rw [lookup_append, lookup_const]
  by_cases h : Cap.fut φ ∈ Q.fcaps
  · rw [ite_eq_left (Proc.mem_futCaps.mpr h), ite_eq_left h]; rfl
  · rw [ite_eq_right (fun hx => h (Proc.mem_futCaps.mp hx)), ite_eq_right h]; rfl

/-- Whether the process holds the name or the send end of the channel. -/
def holdsSend (Q : Proc) (c : Name) (mb : MBox) : Bool :=
  decide (c ∈ Q.fn) || (match mb.ends with | some (cp, _) => decide (cp ∈ Q.fn) | none => false)

theorem holdsSend_iff (Q : Proc) (c : Name) (mb : MBox) :
    holdsSend Q c mb = true ↔ c ∈ Q.fn ∨ ∃ cp cm, mb.ends = some (cp, cm) ∧ cp ∈ Q.fn := by
  unfold holdsSend
  rw [Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h | h)
    · exact .inl h
    · split at h
      · rename_i cp cm he; exact .inr ⟨cp, cm, he, by simpa using h⟩
      · cases h
  · rintro (h | ⟨cp, cm, he, h⟩)
    · exact .inl h
    · exact .inr (by simp [he, h])

/-- (R-ERROR) on the mailboxes. -/
def FState.markMF (S : FState) (Q : Proc) (e : Err) : List (Name × MBox) :=
  S.M.map (fun p => (p.1, if p.2.mark.isNone && holdsSend Q p.1 p.2 then { p.2 with mark := some e } else p.2))

theorem FState.markMF_den (S : FState) (Q : Proc) (e : Err) :
    (fun c => (S.markMF Q e).lookup c) = markM S.den.M Q e := by
  funext c
  unfold FState.markMF markM
  rw [lookup_map_key (fun c (mb : MBox) =>
    if mb.mark.isNone && holdsSend Q c mb then { mb with mark := some e } else mb)]
  show (S.den.M c).map _ = _
  congr 1
  funext mb
  by_cases h : mb.mark = none ∧ (c ∈ Q.fn ∨ ∃ cp cm, mb.ends = some (cp, cm) ∧ cp ∈ Q.fn)
  · rw [ite_eq_left h, ite_eq_left]
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none]
    exact ⟨h.1, (holdsSend_iff Q c mb).mpr h.2⟩
  · rw [ite_eq_right h, ite_eq_right]
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none]
    exact fun hx => h ⟨hx.1, (holdsSend_iff Q c mb).mp hx.2⟩

/-- Whether `g` is among the groups from `h` upwards. -/
def FState.below (S : FState) (h g : GName) : Bool :=
  match S.up (S.G.length + 1) h with | some l => decide (g ∈ l) | none => false

/-- (R-ERROR) on the groups, if every way upwards has an end. -/
def FState.markGF (S : FState) (g : GName) (e : Err) : Option (List (GName × GEntry)) :=
  if S.G.all (fun p => (S.up (S.G.length + 1) p.1).isSome) then
    some (S.G.map (fun p => (p.1,
      if p.1 = g then { p.2 with mark := some e }
      else if S.below p.1 g && p.2.mark.isNone then { p.2 with mark := some .aborted }
      else p.2)))
  else none

theorem mem_of_lookup {α : Type} {l : List (Nat × α)} {n : Nat} {a : α} (h : l.lookup n = some a) :
    (n, a) ∈ l := lookup_memN h
where
  lookup_memN {α : Type} {n : Nat} {a : α} : ∀ {l : List (Nat × α)}, l.lookup n = some a → (n, a) ∈ l
    | [], h => by cases h
    | (m, b) :: l, h => by
      rw [List.lookup_cons] at h
      by_cases e : n = m
      · subst e; simp at h; subst h; exact List.mem_cons_self
      · have : (n == m) = false := by simpa using e
        rw [this] at h
        exact List.mem_cons_of_mem _ (lookup_memN h)

theorem FState.markGF_den {S : FState} {g : GName} {e : Err} {G' : List (GName × GEntry)}
    (h : S.markGF g e = some G') : (fun k => G'.lookup k) = markG S.den g e := by
  unfold FState.markGF at h
  split at h
  · rename_i hall
    cases h
    funext k
    unfold markG
    rw [lookup_map_key (fun k (ge : GEntry) =>
      if k = g then { ge with mark := some e }
      else if S.below k g && ge.mark.isNone then { ge with mark := some .aborted } else ge)]
    show (S.den.G k).map _ = _
    cases hk : S.den.G k with
    | none => rfl
    | some ge =>
      have hk' : S.G.lookup k = some ge := hk
      have hup := List.all_eq_true.mp hall (k, ge) (mem_of_lookup hk')
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hup
      have hb : S.below k g = true ↔ Anc S.den k g := by
        unfold FState.below
        rw [hl]
        simp only [decide_eq_true_eq]
        exact FState.up_iff _ _ _ hl g
      simp only [Option.map_some]
      congr 1
      by_cases hkg : k = g
      · rw [ite_eq_left hkg, ite_eq_left hkg]
      · rw [ite_eq_right hkg, ite_eq_right hkg]
        by_cases ha : Anc S.den k g ∧ ge.mark = none
        · rw [ite_eq_left ha, ite_eq_left]
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none]
          exact ⟨hb.mpr ha.1, ha.2⟩
        · rw [ite_eq_right ha, ite_eq_right]
          simp only [Bool.and_eq_true, Option.isNone_iff_eq_none]
          exact fun hx => ha ⟨hb.mp hx.1, hx.2⟩
  · cases h

end StreamLog
