/-
StreamLog v0.13.14, §3.4: **`count`, `sum`, `min` and `max`, as functions that compute**.

`agg(S)` is defined on a *set* of tuples. A traversal lists its tuples in its own order, and some of them more than once.
`aggOf` counts each once; `aggOf_set` says that neither order nor repetition matters, and `aggOf_values` that the result is a
value of the type that (p-agg) gives it. With these two the theorems on searches and on the perfect model apply
(`Program.AggSet`, `Program.AggValues`).
-/
import StreamLog.Table
import StreamLog.Perfect
import StreamLog.World12

namespace StreamLog

/-! ### Each tuple once -/

/-- The tuples without repetitions. -/
def once : List (List Term) → List (List Term)
  | [] => []
  | w :: ws => if w ∈ ws then once ws else w :: once ws

theorem mem_once {w : List Term} : ∀ {S : List (List Term)}, w ∈ once S ↔ w ∈ S
  | [] => by simp [once]
  | v :: vs => by
    unfold once
    split
    · rename_i h
      rw [mem_once (S := vs)]
      constructor
      · exact List.mem_cons_of_mem _
      · intro hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact h
        · exact hw
    · simp [mem_once (S := vs)]

theorem nodup_once : ∀ S : List (List Term), (once S).Nodup
  | [] => List.nodup_nil
  | v :: vs => by
    unfold once
    split
    · exact nodup_once vs
    · rename_i h
      exact List.nodup_cons.mpr ⟨fun hv => h (mem_once.mp hv), nodup_once vs⟩

/-- The same set gives the same tuples, up to their order. -/
theorem once_perm {S S' : List (List Term)} (h : ∀ w, w ∈ S ↔ w ∈ S') : (once S).Perm (once S') :=
  (List.perm_ext_iff_of_nodup (nodup_once S) (nodup_once S')).mpr
    (fun w => mem_once.trans ((h w).trans mem_once.symm))

/-! ### The aggregates -/

/-- The number in the first column of a tuple. -/
def firstNum : List Term → Option Rat
  | .const a :: _ => a.num
  | _ => none

/-- The sum of the first columns, if all are numbers. -/
def sumFirst : List (List Term) → Option Rat
  | [] => some 0
  | w :: ws =>
    match firstNum w, sumFirst ws with
    | some q, some s => some (q + s)
    | _, _ => none

section

variable (rank : Sym → Nat)

/-- **`agg(S)` of §3.4**, computed from a list of the tuples in any order, with repetitions. -/
def aggOf (k : AggKind) (S : List (List Term)) : Option Term :=
  match k with
  | .count => some (intT (once S).length)
  | .sum => (sumFirst (once S)).map ratTerm
  | .min => (setOf rank (S.filterMap List.head?)).bind List.head?
  | .max => (setOf rank (S.filterMap List.head?)).bind List.getLast?

theorem sumFirst_perm {S S' : List (List Term)} (h : S.Perm S') : sumFirst S = sumFirst S' := by
  induction h with
  | nil => rfl
  | cons w _ ih => simp only [sumFirst, ih]
  | swap v w l =>
    simp only [sumFirst]
    cases firstNum v <;> cases firstNum w <;> cases sumFirst l <;> simp
    rename_i a b c
    rw [← Rat.add_assoc, ← Rat.add_assoc, Rat.add_comm b a]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem setOf_congr {l l' : List Term} (h : ∀ v, v ∈ l ↔ v ∈ l') : setOf rank l = setOf rank l' := by
  cases e : setOf rank l with
  | some ws =>
    obtain ⟨h₁, h₂⟩ := setOf_iff.mp e
    exact (setOf_iff.mpr ⟨h₁, fun v => (h₂ v).trans (h v)⟩).symm
  | none =>
    cases e' : setOf rank l' with
    | none => rfl
    | some ws =>
      obtain ⟨h₁, h₂⟩ := setOf_iff.mp e'
      rw [setOf_iff.mpr ⟨h₁, fun v => (h₂ v).trans (h v).symm⟩] at e
      cases e

/-- **The aggregate of a set of tuples**: neither the order nor a repetition changes it. -/
theorem aggOf_set (k : AggKind) (S S' : List (List Term)) (h : ∀ w, w ∈ S ↔ w ∈ S') :
    aggOf rank k S = aggOf rank k S' := by
  have hh : ∀ v, v ∈ S.filterMap List.head? ↔ v ∈ S'.filterMap List.head? := by
    intro v
    simp only [List.mem_filterMap]
    exact ⟨fun ⟨w, hw, e⟩ => ⟨w, (h w).mp hw, e⟩, fun ⟨w, hw, e⟩ => ⟨w, (h w).mpr hw, e⟩⟩
  cases k with
  | count => simp only [aggOf, (once_perm h).length_eq]
  | sum => simp only [aggOf, sumFirst_perm (once_perm h)]
  | min => simp only [aggOf, setOf_congr rank hh]
  | max => simp only [aggOf, setOf_congr rank hh]

variable {D : Decls} {Δ : NCtx}

/-- The sum of integers is one. -/
theorem sumFirst_int : ∀ {S : List (List Term)} {q : Rat},
    (∀ w, w ∈ S → ∃ n rest, w = .const (.int n) :: rest) → sumFirst S = some q → ∃ n : Int, q = n
  | [], _, _, h => by cases h; exact ⟨0, rfl⟩
  | w :: ws, q, hS, h => by
    obtain ⟨n, rest, rfl⟩ := hS w List.mem_cons_self
    simp only [sumFirst, firstNum, Const.num] at h
    cases hs : sumFirst ws with
    | none => rw [hs] at h; cases h
    | some s =>
      obtain ⟨m, rfl⟩ := sumFirst_int (fun w hw => hS w (List.mem_cons_of_mem _ hw)) hs
      rw [hs] at h
      cases h
      exact ⟨n + m, (Rat.intCast_add n m).symm⟩

/-- The first column of typed tuples. -/
theorem first_typed {τ : Ty} {τs : List Ty} {S : List (List Term)}
    (h : ∀ w, w ∈ S → w.length = (τ :: τs).length ∧ ∀ p, p ∈ w.zip (τ :: τs) → VW D Δ p.2 p.1) :
    ∀ w, w ∈ S → ∃ v rest, w = v :: rest ∧ VW D Δ τ v := by
  intro w hw
  obtain ⟨h₁, h₂⟩ := h w hw
  cases w with
  | nil => cases h₁
  | cons v rest => exact ⟨v, rest, rfl, h₂ (v, τ) (by simp)⟩

/-- **The value of an aggregate has the type that (p-agg) gives it.** -/
theorem aggOf_values (k : AggKind) (τs : List Ty) (τ : Ty) (S : List (List Term)) (v : Term)
    (hr : AggRes D k τs τ)
    (hS : ∀ w, w ∈ S → w.length = τs.length ∧ ∀ p, p ∈ w.zip τs → VW D Δ p.2 p.1)
    (h : aggOf rank k S = some v) : VW D Δ τ v := by
  have hfirst : ∀ {τ : Ty} {τs : List Ty} {u : Term} {ws : List Term},
      (∀ w, w ∈ S → w.length = (τ :: τs).length ∧ ∀ p, p ∈ w.zip (τ :: τs) → VW D Δ p.2 p.1) →
      setOf rank (S.filterMap List.head?) = some ws → u ∈ ws → VW D Δ τ u := by
    intro τ τs u ws hS hw hu
    obtain ⟨w, hw', e⟩ := List.mem_filterMap.mp (((setOf_iff.mp hw).2 u).mp hu)
    obtain ⟨v, rest, rfl, hv⟩ := first_typed hS w hw'
    cases e
    exact hv
  cases hr with
  | count =>
    simp only [aggOf, Option.some.injEq] at h
    subst h
    exact ⟨fun z hz => (by cases hz), .const .int⟩
  | sumInt =>
    obtain ⟨q, hq, rfl⟩ := of_map (f := ratTerm) h
    obtain ⟨n, rfl⟩ := sumFirst_int (fun w hw => by
      obtain ⟨v, rest, rfl, _, hv⟩ := first_typed hS w (mem_once.mp hw)
      cases hv with
      | var hx => cases hx
      | const hc => cases hc with | int => exact ⟨_, rest, rfl⟩) hq
    have e : ratTerm ((n : Int) : Rat) = .const (.int n) := by simp [ratTerm]
    rw [e]
    exact ⟨fun z hz => (by cases hz), .const .int⟩
  | sumRat =>
    obtain ⟨q, _, rfl⟩ := of_map (f := ratTerm) h
    exact ⟨fun z hz => (by rw [ratTerm_vars] at hz; cases hz), ratTerm_typed Δ _ q⟩
  | min _ =>
    obtain ⟨ws, hw, hv⟩ := Option.bind_eq_some_iff.mp h
    exact hfirst hS hw (List.mem_of_head? hv)
  | max _ =>
    obtain ⟨ws, hw, hv⟩ := Option.bind_eq_some_iff.mp h
    exact hfirst hS hw (List.mem_of_getLast? hv)

end

/-- A program with the table of §1.8 and the aggregates of §3.4 satisfies what the theorems on searches and on the perfect
model ask of both. -/
theorem Program.Standard.aggregates {P : Program} {rank : Sym → Nat} (h : P.Standard rank)
    (ha : ∀ k S, P.aggregate k S = aggOf rank k S) :
    BuiltinsOk P ∧ P.InterpGround ∧ P.AggSet ∧ P.AggValues :=
  ⟨table_ok rank h, h.ground, fun k S S' hS => by rw [ha, ha]; exact aggOf_set rank k S S' hS,
    fun Δ k τs τ S v hr hS hv => aggOf_values rank k τs τ S v hr hS (by rw [← ha]; exact hv)⟩

end StreamLog
