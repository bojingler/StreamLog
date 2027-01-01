/-
StreamLog v0.13.14, §1.2, §1.3: **the canonical order and the values, as functions that compute**.

`Order.lean` has the order `≺` of §1.2 as a relation, clause by clause (`Term.Prec`). Here it is a
function (`Term.precB`), with the proof that the two are the same (`Term.precB_iff`); so are
equality of terms (`Term.decEq`) and being a value (`Term.valueB`, `Term.valueB_iff`). They are the
first part of something proven that runs: a checker of recorded runs, and later the whole machine.
-/
import StreamLog.Order

namespace StreamLog

/-! ### Equality -/

mutual
/-- Equality of terms, as a function. -/
def Term.eqB : Term → Term → Bool
  | .var x, .var y => x == y
  | .const a, .const b => decide (a = b)
  | .con g ts, .con h us => decide (g = h) && Term.eqLB ts us
  | .name n, .name m => decide (n = m)
  | .setv ts, .setv us => Term.eqLB ts us
  | _, _ => false
/-- Equality of sequences of terms, as a function. -/
def Term.eqLB : List Term → List Term → Bool
  | [], [] => true
  | t :: ts, u :: us => Term.eqB t u && Term.eqLB ts us
  | _, _ => false
end

mutual
theorem Term.eqB_iff : ∀ t u : Term, Term.eqB t u = true ↔ t = u
  | .var _, u => by cases u <;> simp [Term.eqB]
  | .const _, u => by cases u <;> simp [Term.eqB]
  | .name _, u => by cases u <;> simp [Term.eqB]
  | .con _ ts, u => by cases u <;> simp [Term.eqB, Term.eqLB_iff ts]
  | .setv ts, u => by cases u <;> simp [Term.eqB, Term.eqLB_iff ts]
theorem Term.eqLB_iff : ∀ ts us : List Term, Term.eqLB ts us = true ↔ ts = us
  | [], us => by cases us <;> simp [Term.eqLB]
  | t :: ts, us => by cases us <;> simp [Term.eqLB, Term.eqB_iff t, Term.eqLB_iff ts]
end

instance Term.decEq : DecidableEq Term := fun t u =>
  decidable_of_iff _ (Term.eqB_iff t u)

/-! ### The canonical order -/

section Prec

variable (rank : Sym → Nat)

/-- `≺` between constants: numbers by size, strings by their scalar values, constants of a data
type by the order of their declaration. -/
def Const.precB (a b : Const) : Bool :=
  match a.num, b.num with
  | some p, some q => decide (p < q)
  | _, _ =>
    match a, b with
    | .str s, .str s' => decide (s < s')
    | .sym g, .sym g' => decide (rank g < rank g')
    | _, _ => false

mutual
/-- **`v ≺ w` (§1.2), as a function.** -/
def Term.precB : Term → Term → Bool
  | .const a, .const b => a.precB rank b
  | .con g vs, .con g' ws =>
      decide (rank g < rank g') || (decide (g = g') && Term.precLB vs ws)
  | .const (.sym a), .con g _ => decide (rank a < rank g)
  | .con g _, .const (.sym a) => decide (rank g < rank a)
  | .setv vs, .setv ws => Term.precLB vs ws
  | _, _ => false
/-- The lexicographic order of sequences, as a function. -/
def Term.precLB : List Term → List Term → Bool
  | [], _ :: _ => true
  | v :: vs, w :: ws => Term.precB v w || (decide (v = w) && Term.precLB vs ws)
  | _, _ => false
end

theorem Const.precB_iff (a b : Const) :
    a.precB rank b = true ↔ Term.Prec rank (.const a) (.const b) := by
  constructor
  · intro h
    cases a <;> cases b <;> simp [Const.precB, Const.num] at h
    · exact .num rfl rfl h
    · exact .num rfl rfl h
    · exact .num rfl rfl h
    · exact .num rfl rfl h
    · exact .str h
    · exact .head rfl rfl h
  · intro h
    cases h with
    | num ha hb hl => simp [Const.precB, ha, hb, hl]
    | str hl => simpa [Const.precB, Const.num] using hl
    | head hv hw hl =>
      cases a <;> cases b <;> simp [Term.headSym] at hv hw
      subst hv; subst hw
      simpa [Const.precB, Const.num] using hl

mutual
/-- **The function is the order of §1.2.** -/
theorem Term.precB_iff : ∀ v w : Term, Term.precB rank v w = true ↔ Term.Prec rank v w
  | .var _, w => by
    constructor
    · intro h; cases w <;> simp [Term.precB] at h
    · intro h; cases h with | head hv _ _ => cases hv
  | .name _, w => by
    constructor
    · intro h; cases w <;> simp [Term.precB] at h
    · intro h; cases h with | head hv _ _ => cases hv
  | .const a, w => by
    cases w with
    | const b => simpa [Term.precB] using Const.precB_iff rank a b
    | con g ws =>
      constructor
      · intro h
        cases a <;> simp [Term.precB] at h
        exact .head rfl rfl h
      · intro h
        cases h with
        | head hv hw hl =>
          cases a <;> simp [Term.headSym] at hv hw
          subst hv; subst hw
          simpa [Term.precB] using hl
    | var _ | name _ | setv _ =>
      constructor
      · intro h; cases a <;> simp [Term.precB] at h
      · intro h; cases h with | head _ hw _ => cases hw
  | .con g vs, w => by
    cases w with
    | con g' ws =>
      have ih := Term.precLB_iff vs ws
      constructor
      · intro h
        simp only [Term.precB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with h | ⟨rfl, h⟩
        · exact .head rfl rfl h
        · exact .args (ih.mp h)
      · intro h
        simp only [Term.precB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        cases h with
        | head hv hw hl => cases hv; cases hw; exact .inl hl
        | args hl => exact .inr ⟨rfl, ih.mpr hl⟩
    | const b =>
      constructor
      · intro h
        cases b <;> simp [Term.precB] at h
        exact .head rfl rfl h
      · intro h
        cases h with
        | head hv hw hl =>
          cases b <;> simp [Term.headSym] at hv hw
          subst hv; subst hw
          simpa [Term.precB] using hl
    | var _ | name _ | setv _ =>
      constructor
      · intro h; simp [Term.precB] at h
      · intro h; cases h with | head _ hw _ => cases hw
  | .setv vs, w => by
    cases w with
    | setv ws =>
      have ih := Term.precLB_iff vs ws
      constructor
      · intro h
        exact .setv (ih.mp (by simpa [Term.precB] using h))
      · intro h
        cases h with
        | head hv _ _ => cases hv
        | setv hl => simpa [Term.precB] using ih.mpr hl
    | const b =>
      constructor
      · intro h; cases b <;> simp [Term.precB] at h
      · intro h; cases h with | head hv _ _ => cases hv
    | var _ | name _ | con _ _ =>
      constructor
      · intro h; simp [Term.precB] at h
      · intro h; cases h with | head hv _ _ => cases hv
theorem Term.precLB_iff : ∀ vs ws : List Term, Term.precLB rank vs ws = true ↔ Term.PrecL rank vs ws
  | [], ws => by
    cases ws with
    | nil => exact ⟨fun h => by simp [Term.precLB] at h, fun h => by cases h⟩
    | cons w ws => exact ⟨fun _ => .nil, fun _ => by simp [Term.precLB]⟩
  | v :: vs, ws => by
    cases ws with
    | nil => exact ⟨fun h => by simp [Term.precLB] at h, fun h => by cases h⟩
    | cons w ws =>
      have ih := Term.precB_iff v w
      have ihL := Term.precLB_iff vs ws
      constructor
      · intro h
        simp only [Term.precLB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        rcases h with h | ⟨rfl, h⟩
        · exact .head (ih.mp h)
        · exact .tail (ihL.mp h)
      · intro h
        simp only [Term.precLB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        cases h with
        | head hl => exact .inl (ih.mpr hl)
        | tail hl => exact .inr ⟨rfl, ihL.mpr hl⟩
end

/-! ### Values -/

/-- Strictly ascending in `≺`, each element against all that follow. -/
def Term.ascendingB : List Term → Bool
  | [] => true
  | v :: vs => vs.all (fun w => Term.precB rank v w) && Term.ascendingB vs

theorem Term.ascendingB_iff : ∀ vs : List Term,
    Term.ascendingB rank vs = true ↔ vs.Pairwise (Term.Prec rank)
  | [] => by simp [Term.ascendingB]
  | v :: vs => by
    simp [Term.ascendingB, Term.ascendingB_iff vs, List.pairwise_cons, Term.precB_iff]

mutual
/-- Whether a term is a value in the sense of §1.3: ground, each set in canonical order. -/
def Term.valueB : Term → Bool
  | .var _ => false
  | .const _ => true
  | .name _ => true
  | .con _ ts => Term.valueLB ts
  | .setv vs => Term.ascendingB rank vs && Term.valueLB vs
def Term.valueLB : List Term → Bool
  | [] => true
  | t :: ts => Term.valueB t && Term.valueLB ts
end

variable {rank}

mutual
/-- **The function is being a value**, in a program whose order is that of §1.2. -/
theorem Term.valueB_iff {P : Program} (h : ∀ v w, P.lt v w ↔ Term.Prec rank v w) :
    ∀ t : Term, Term.valueB rank t = true ↔ P.IsValue t
  | .var _ => ⟨fun hv => by simp [Term.valueB] at hv, fun hv => by cases hv⟩
  | .const _ => ⟨fun _ => .const, fun _ => by simp [Term.valueB]⟩
  | .name _ => ⟨fun _ => .name, fun _ => by simp [Term.valueB]⟩
  | .con _ ts => by
    have ih := Term.valueLB_iff h ts
    exact ⟨fun hv => .con (ih.mp (by simpa [Term.valueB] using hv)),
      fun hv => by cases hv with | con ha => simpa [Term.valueB] using ih.mpr ha⟩
  | .setv vs => by
    have ih := Term.valueLB_iff h vs
    have hp : P.canonical vs ↔ vs.Pairwise (Term.Prec rank) :=
      ⟨fun hc => hc.imp (h _ _).mp, fun hc => hc.imp (h _ _).mpr⟩
    constructor
    · intro hv
      simp only [Term.valueB, Bool.and_eq_true] at hv
      exact .setv (hp.mpr ((Term.ascendingB_iff rank vs).mp hv.1)) (ih.mp hv.2)
    · intro hv
      cases hv with
      | setv hc ha =>
        simp only [Term.valueB, Bool.and_eq_true]
        exact ⟨(Term.ascendingB_iff rank vs).mpr (hp.mp hc), ih.mpr ha⟩
theorem Term.valueLB_iff {P : Program} (h : ∀ v w, P.lt v w ↔ Term.Prec rank v w) :
    ∀ ts : List Term, Term.valueLB rank ts = true ↔ ∀ t, t ∈ ts → P.IsValue t
  | [] => by simp [Term.valueLB]
  | t :: ts => by
    simp [Term.valueLB, Term.valueB_iff h t, Term.valueLB_iff h ts]
end

end Prec

end StreamLog
