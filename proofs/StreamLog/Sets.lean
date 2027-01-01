/-
StreamLog v0.13.14, §1.3, §1.8: **set values by insertion**.

`setOf rank l` is the set value with the elements of `l`, as the one ascending list of them
(`setOf_iff`), or nothing if the elements are not comparable, which values of one type always are
(`setOf_total`).
-/
import StreamLog.Values

namespace StreamLog

section

variable (rank : Sym → Nat)

/-- Puts `v` at its place, unless it is there. -/
def insertV (v : Term) : List Term → List Term
  | [] => [v]
  | w :: ws =>
    if v = w then w :: ws
    else if Term.precB rank v w then v :: w :: ws
    else w :: insertV v ws

/-- All of them, one after another. -/
def insertAll : List Term → List Term
  | [] => []
  | v :: vs => insertV rank v (insertAll vs)

/-- The ascending list with the elements of `l`, if there is one. -/
def setOf (l : List Term) : Option (List Term) :=
  if Term.ascendingB rank (insertAll rank l) then some (insertAll rank l) else none

variable {rank}

theorem mem_insertV {v x : Term} : ∀ {ws : List Term}, x ∈ insertV rank v ws ↔ x = v ∨ x ∈ ws
  | [] => by simp [insertV]
  | w :: ws => by
    unfold insertV
    split
    · rename_i e
      subst e
      simp
    · split
      · simp
      · simp only [List.mem_cons, mem_insertV (ws := ws)]
        constructor
        · rintro (h | h | h)
          · exact .inr (.inl h)
          · exact .inl h
          · exact .inr (.inr h)
        · rintro (h | h | h)
          · exact .inr (.inl h)
          · exact .inl h
          · exact .inr (.inr h)

theorem mem_insertAll {x : Term} : ∀ {l : List Term}, x ∈ insertAll rank l ↔ x ∈ l
  | [] => by simp [insertAll]
  | v :: vs => by simp [insertAll, mem_insertV, mem_insertAll (l := vs)]

/-- Two elements are equal or comparable. -/
def Comparable (rank : Sym → Nat) (l : List Term) : Prop :=
  ∀ v w, v ∈ l → w ∈ l → v = w ∨ Term.Prec rank v w ∨ Term.Prec rank w v

theorem insertV_ascending {v : Term} : ∀ {ws : List Term}, ws.Pairwise (Term.Prec rank) →
    (∀ w, w ∈ ws → v = w ∨ Term.Prec rank v w ∨ Term.Prec rank w v) →
    (insertV rank v ws).Pairwise (Term.Prec rank)
  | [], _, _ => by simp [insertV]
  | w :: ws, hp, hc => by
    have hp' := List.pairwise_cons.mp hp
    unfold insertV
    split
    · exact hp
    · rename_i hne
      split
      · rename_i hl
        have hl' := (Term.precB_iff rank v w).mp hl
        refine List.pairwise_cons.mpr ⟨fun x hx => ?_, hp⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hl'
        · exact Term.Prec.trans w hl' (hp'.1 x hx)
      · rename_i hl
        have hw : Term.Prec rank w v := by
          rcases hc w List.mem_cons_self with e | h | h
          · exact absurd e hne
          · exact absurd ((Term.precB_iff rank v w).mpr h) hl
          · exact h
        refine List.pairwise_cons.mpr ⟨fun x hx => ?_,
          insertV_ascending hp'.2 (fun x hx => hc x (List.mem_cons_of_mem _ hx))⟩
        rcases mem_insertV.mp hx with rfl | hx
        · exact hw
        · exact hp'.1 x hx

theorem insertAll_ascending : ∀ {l : List Term}, Comparable rank l →
    (insertAll rank l).Pairwise (Term.Prec rank)
  | [], _ => List.Pairwise.nil
  | v :: _, h =>
    insertV_ascending
      (insertAll_ascending (fun a b ha hb => h a b (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb)))
      (fun w hw => h v w List.mem_cons_self (List.mem_cons_of_mem _ (mem_insertAll.mp hw)))

/-- The elements of an ascending list are comparable. -/
theorem comparable_of_ascending : ∀ {l : List Term}, l.Pairwise (Term.Prec rank) → Comparable rank l
  | [], _ => fun _ _ h => by cases h
  | x :: xs, h => by
    have h' := List.pairwise_cons.mp h
    intro v w hv hw
    rcases List.mem_cons.mp hv with e | hv₁
    · rcases List.mem_cons.mp hw with e' | hw₁
      · exact .inl (e.trans e'.symm)
      · exact .inr (.inl (e ▸ h'.1 w hw₁))
    · rcases List.mem_cons.mp hw with e' | hw₁
      · exact .inr (.inr (e' ▸ h'.1 v hv₁))
      · exact comparable_of_ascending h'.2 v w hv₁ hw₁

/-- There is only one ascending list with given elements. -/
theorem ascending_unique : ∀ {l l' : List Term}, l.Pairwise (Term.Prec rank) →
    l'.Pairwise (Term.Prec rank) → (∀ v, v ∈ l ↔ v ∈ l') → l = l'
  | [], [], _, _, _ => rfl
  | [], y :: ys, _, _, h => absurd ((h y).mpr List.mem_cons_self) List.not_mem_nil
  | x :: xs, [], _, _, h => absurd ((h x).mp List.mem_cons_self) List.not_mem_nil
  | x :: xs, y :: ys, hp, hq, h => by
    have hp' := List.pairwise_cons.mp hp
    have hq' := List.pairwise_cons.mp hq
    have e : x = y := by
      rcases List.mem_cons.mp ((h x).mp List.mem_cons_self) with e | hx
      · exact e
      · rcases List.mem_cons.mp ((h y).mpr List.mem_cons_self) with e | hy
        · exact e.symm
        · exact absurd (Term.Prec.trans y (hp'.1 y hy) (hq'.1 x hx)) (Term.Prec.irrefl x)
    subst e
    refine congrArg (x :: ·) (ascending_unique hp'.2 hq'.2 (fun v => ?_))
    constructor
    · intro hv
      rcases List.mem_cons.mp ((h v).mp (List.mem_cons_of_mem _ hv)) with rfl | h'
      · exact absurd (hp'.1 v hv) (Term.Prec.irrefl v)
      · exact h'
    · intro hv
      rcases List.mem_cons.mp ((h v).mpr (List.mem_cons_of_mem _ hv)) with rfl | h'
      · exact absurd (hq'.1 v hv) (Term.Prec.irrefl v)
      · exact h'

/-- **What `setOf` computes**: the ascending list with the elements of `l`. -/
theorem setOf_iff {l ws : List Term} :
    setOf rank l = some ws ↔ ws.Pairwise (Term.Prec rank) ∧ ∀ v, v ∈ ws ↔ v ∈ l := by
  unfold setOf
  constructor
  · intro h
    split at h
    · rename_i ha
      cases h
      exact ⟨(Term.ascendingB_iff rank _).mp ha, fun _ => mem_insertAll⟩
    · cases h
  · rintro ⟨hp, hm⟩
    have hc : Comparable rank l := fun v w hv hw =>
      comparable_of_ascending hp v w ((hm v).mpr hv) ((hm w).mpr hw)
    have ha := insertAll_ascending hc
    rw [ite_eq_left ((Term.ascendingB_iff rank _).mpr ha)]
    exact congrArg some (ascending_unique ha hp (fun v => mem_insertAll.trans (hm v).symm))

/-- Values of one type always have a set. -/
theorem setOf_total {D : Decls} (hr : D.RankOk rank) {l : List Term} {τ : Ty}
    (h : ∀ v, v ∈ l → HasTy D NCtx.empty Ctx.empty v τ) : ∃ ws, setOf rank l = some ws :=
  ⟨_, setOf_iff.mpr ⟨insertAll_ascending
    (fun v w hv hw => Term.Prec.total hr v w τ (h v hv) (h w hw)), fun _ => mem_insertAll⟩⟩

end

end StreamLog
