/-
StreamLog v0.13.14, §1.8: **the complete table of the built-ins, as functions that compute**.

The results of §4 hold for every table of built-ins that satisfies (B1) to (B4) (`BuiltinsOk`). Until
now that was shown for `member` and for three rows of a fixture. Here are all rows of the table
of §1.8 (`rows`), and the theorem that a program whose built-ins are these satisfies the conditions
(`table_ok`).

Every built-in but `member` has at most one completion at every input. Such a row (`Row`) reads as it
does in the specification: the values at the `+` positions (`give`), and what stands at the `−`
positions, if anything (`out`). `⟦b⟧` is the set of tuples that come from that (`Row.meaning`).
For the rows on sets, `out` computes by insertion, and `setOf_iff` says what the result is: the one
ascending list with the right elements.
-/
import StreamLog.Sets
import StreamLog.Builtin

namespace StreamLog

/-! ### Rows with at most one completion -/

/-- A row of the table with at most one completion at every input. -/
structure Row where
  schema : Schema
  /-- what the values at the `+` positions stand for, such as two integers -/
  Inp : Type
  /-- the values at the `+` positions -/
  give : Inp → List Term
  /-- reads them -/
  read : List Term → Option Inp
  read_iff : ∀ ts a, read ts = some a ↔ ts = give a
  /-- the values at the `−` positions, or none -/
  out : Inp → Option (List Term)
  inLen : ∀ a, (give a).length = (schema.modes.filter (· = .inp)).length
  outLen : ∀ a w, out a = some w → w.length = (schema.modes.filter (· = .out)).length

/-- `⟦b⟧` of a row: the tuples with the values of some input at the `+` positions and its result at
the `−` positions. -/
def Row.meaning (r : Row) (tup : List Term) : Prop :=
  ∃ a w, r.out a = some w ∧ tup.length = r.schema.length ∧
    pick .inp r.schema.modes tup = r.give a ∧ pick .out r.schema.modes tup = w

/-- The completions of a row. -/
def Row.run (r : Row) (vin : List Term) : List (List Term) :=
  match r.read vin with
  | some a => (r.out a).toList
  | none => []

/-- Two sequences, one for the `+` and one for the `−` positions, make one tuple. -/
theorem Row.weave {α : Type} : ∀ (ms : List IO) (vin wout : List α),
    vin.length = (ms.filter (· = .inp)).length → wout.length = (ms.filter (· = .out)).length →
    ∃ tup : List α, tup.length = ms.length ∧ pick .inp ms tup = vin ∧ pick .out ms tup = wout
  | [], vin, wout, hi, ho => by
    simp at hi ho
    subst hi; subst ho
    exact ⟨[], rfl, rfl, rfl⟩
  | .inp :: ms, [], _, hi, _ => by simp at hi
  | .inp :: ms, v :: vin, wout, hi, ho => by
    obtain ⟨tup, h₁, h₂, h₃⟩ := Row.weave ms vin wout (by simpa using hi) (by simpa using ho)
    exact ⟨v :: tup, by simp [h₁], by simp [pick, h₂], by simp [pick, h₃]⟩
  | .out :: ms, _, [], _, ho => by simp at ho
  | .out :: ms, vin, w :: wout, hi, ho => by
    obtain ⟨tup, h₁, h₂, h₃⟩ := Row.weave ms vin wout (by simpa using hi) (by simpa using ho)
    exact ⟨w :: tup, by simp [h₁], by simp [pick, h₂], by simp [pick, h₃]⟩

/-- What is left to show for a row: its types are name-free, and its result has them. -/
structure Row.Typed (D : Decls) (r : Row) : Prop where
  nameFree : ∀ sig, IsInstance D r.schema sig → ∀ e, e ∈ sig → e.2.NameFree D
  typed : ∀ s, InstSubst D s → ∀ (Δ : NCtx) a w, r.out a = some w →
    TyL D Δ Ctx.empty (r.give a) (pick .inp r.schema.modes ((r.schema.inst s).map Prod.snd)) →
    TyL D Δ Ctx.empty w (pick .out r.schema.modes ((r.schema.inst s).map Prod.snd))

/-- **A row with at most one completion satisfies (B1) to (B4).** -/
theorem Row.ok {P : Program} {b : Sym} (r : Row) (ht : r.Typed P.D)
    (hi : P.interp b = r.meaning) (hc : P.completions b = r.run) : BuiltinOk P b r.schema where
  nameFree := ht.nameFree
  complete := by
    intro vin wout
    rw [hc]
    unfold Row.run Program.Completes
    rw [hi]
    constructor
    · intro h
      split at h
      · rename_i a ha
        have hw : r.out a = some wout := by simpa using h
        have hv := (r.read_iff vin a).mp ha
        obtain ⟨tup, h₁, h₂, h₃⟩ := Row.weave r.schema.modes vin wout
          (by rw [hv]; exact r.inLen a) (r.outLen a wout hw)
        have hl : tup.length = r.schema.length := by rw [h₁]; simp [Schema.modes]
        exact ⟨tup, ⟨a, wout, hw, hl, by rw [h₂, hv], h₃⟩, hl, h₂, h₃⟩
      · cases h
    · rintro ⟨tup, ⟨a, w, hw, _, h₁, h₂⟩, _, h₃, h₄⟩
      have ha : r.read vin = some a := (r.read_iff vin a).mpr (by rw [← h₃, h₁])
      rw [ha]
      have : w = wout := by rw [← h₂, h₄]
      subst this
      simp [hw]
  sorted := by
    intro vin _
    rw [hc]
    unfold Row.run
    split
    · rename_i a _
      cases r.out a with
      | none => exact List.Pairwise.nil
      | some w => exact List.pairwise_singleton _ _
    · exact List.Pairwise.nil
  typed := by
    intro sig hsig Δ vin wout hv hw
    obtain ⟨s, hs, rfl⟩ := hsig
    rw [hc] at hw
    unfold Row.run at hw
    split at hw
    · rename_i a ha
      have hw' : r.out a = some wout := by simpa using hw
      rw [(r.read_iff vin a).mp ha] at hv
      exact ht.typed s hs Δ a wout hw' hv
    · cases hw

/-! ### Reading values -/

/-- How a value of one kind is written and read. -/
structure Reader where
  α : Type
  give : α → Term
  read : Term → Option α
  read_iff : ∀ t a, read t = some a ↔ t = give a

/-- Integers. -/
@[reducible] def rInt : Reader where
  α := Int
  give n := .const (.int n)
  read | .const (.int n) => some n | _ => none
  read_iff t a := by
    constructor
    · intro h; split at h <;> simp_all
    · rintro rfl; rfl

/-- The value of a rational number: a whole one is the literal of the integer (§1.2, (lit)). -/
def ratTerm (q : Rat) : Term := if q.den = 1 then .const (.int q.num) else .const (.rat q)

/-- Rational numbers. -/
@[reducible] def rRat : Reader where
  α := Rat
  give := ratTerm
  read
    | .const (.int n) => some n
    | .const (.rat q) => if q.den = 1 then none else some q
    | _ => none
  read_iff t a := by
    constructor
    · intro h
      split at h
      · cases h
        simp [ratTerm]
      · split at h
        · cases h
        · rename_i hq
          cases h
          simp [ratTerm, hq]
      · cases h
    · rintro rfl
      unfold ratTerm
      by_cases hq : a.den = 1
      · rw [ite_eq_left hq]
        exact congrArg some (Rat.ext (by simp) (by simp [hq]))
      · rw [ite_eq_right hq]
        simp [hq]

/-- Strings. -/
@[reducible] def rStr : Reader where
  α := String
  give s := .const (.str s)
  read | .const (.str s) => some s | _ => none
  read_iff t a := by
    constructor
    · intro h; split at h <;> simp_all
    · rintro rfl; rfl

/-- Sets, as they are listed. -/
@[reducible] def rSet : Reader where
  α := List Term
  give vs := .setv vs
  read | .setv vs => some vs | _ => none
  read_iff t a := by
    constructor
    · intro h; split at h <;> simp_all
    · rintro rfl; rfl

/-- Any value. -/
@[reducible] def rAny : Reader where
  α := Term
  give v := v
  read v := some v
  read_iff t a := by simp

theorem outs_length (outs : List Ty) :
    ((outs.map (fun _ => IO.out)).filter (· = .out)).length = outs.length := by
  induction outs with
  | nil => rfl
  | cons _ _ ih => simpa using ih

/-- A row with one input. -/
def Row.one (A : Reader) (τ : Ty) (outs : List Ty) (f : A.α → Option (List Term))
    (h : ∀ a w, f a = some w → w.length = outs.length) : Row where
  schema := (.inp, τ) :: outs.map (fun σ => (.out, σ))
  Inp := A.α
  give a := [A.give a]
  read | [t] => A.read t | _ => none
  read_iff ts a := by
    constructor
    · intro hr
      split at hr
      · rw [(A.read_iff _ _).mp hr]
      · cases hr
    · rintro rfl; exact (A.read_iff _ _).mpr rfl
  out := f
  inLen a := by simp [Schema.modes, Function.comp_def]
  outLen a w hw := by rw [h a w hw]; simp [Schema.modes, Function.comp_def, outs_length]

/-- A row with two inputs. -/
def Row.two (A B : Reader) (τ σ : Ty) (outs : List Ty) (f : A.α → B.α → Option (List Term))
    (h : ∀ a b w, f a b = some w → w.length = outs.length) : Row where
  schema := (.inp, τ) :: (.inp, σ) :: outs.map (fun σ => (.out, σ))
  Inp := A.α × B.α
  give a := [A.give a.1, B.give a.2]
  read
    | [t, u] => match A.read t, B.read u with | some a, some b => some (a, b) | _, _ => none
    | _ => none
  read_iff ts a := by
    constructor
    · intro hr
      split at hr
      · split at hr
        · rename_i h₁ h₂
          cases hr
          rw [(A.read_iff _ _).mp h₁, (B.read_iff _ _).mp h₂]
        · cases hr
      · cases hr
    · rintro rfl
      simp [(A.read_iff _ _).mpr rfl, (B.read_iff _ _).mpr rfl]
  out a := f a.1 a.2
  inLen a := by simp [Schema.modes, Function.comp_def]
  outLen a w hw := by rw [h a.1 a.2 w hw]; simp [Schema.modes, Function.comp_def, outs_length]

/-- A row with three inputs. -/
def Row.three (A B C : Reader) (τ σ ρ : Ty) (outs : List Ty)
    (f : A.α → B.α → C.α → Option (List Term))
    (h : ∀ a b c w, f a b c = some w → w.length = outs.length) : Row where
  schema := (.inp, τ) :: (.inp, σ) :: (.inp, ρ) :: outs.map (fun σ => (.out, σ))
  Inp := A.α × B.α × C.α
  give a := [A.give a.1, B.give a.2.1, C.give a.2.2]
  read
    | [t, u, v] =>
      match A.read t, B.read u, C.read v with
      | some a, some b, some c => some (a, b, c)
      | _, _, _ => none
    | _ => none
  read_iff ts a := by
    constructor
    · intro hr
      split at hr
      · split at hr
        · rename_i h₁ h₂ h₃
          cases hr
          rw [(A.read_iff _ _).mp h₁, (B.read_iff _ _).mp h₂, (C.read_iff _ _).mp h₃]
        · cases hr
      · cases hr
    · rintro rfl
      simp [(A.read_iff _ _).mpr rfl, (B.read_iff _ _).mpr rfl, (C.read_iff _ _).mpr rfl]
  out a := f a.1 a.2.1 a.2.2
  inLen a := by simp [Schema.modes, Function.comp_def]
  outLen a w hw := by rw [h a.1 a.2.1 a.2.2 w hw]; simp [Schema.modes, Function.comp_def, outs_length]

/-! ### What the rows compute -/

/-- Numerals of §1.8: digits without leading zeros, `0` for zero, `-` in front of a negative number. -/
def numeral (n : Int) : String :=
  String.ofList (if n < 0 then '-' :: Nat.toDigits 10 n.natAbs else Nat.toDigits 10 n.natAbs)

/-- The number of one or more decimal digits. -/
def digitsVal (cs : List Char) : Option Nat :=
  if cs ≠ [] ∧ cs.all Char.isDigit then some (Nat.ofDigitChars 10 cs 0) else none

/-- The integer denoted by an optional `-` followed by one or more digits. -/
def readInt (s : String) : Option Int :=
  match s.toList with
  | '-' :: cs => (digitsVal cs).map (fun n => -(n : Int))
  | cs => (digitsVal cs).map (fun n => (n : Int))

/-- `n` scalar values of `s` from position `i`. -/
def slice (s : String) (i n : Int) : Option String :=
  if 0 ≤ i ∧ 0 ≤ n ∧ i + n ≤ s.length then
    some (String.ofList ((s.toList.drop i.toNat).take n.toNat))
  else none

/-- The scalar value at position `i` of `s`. -/
def charAt (s : String) (i : Int) : Option Char :=
  if 0 ≤ i then s.toList[i.toNat]? else none

/-- The string of the one scalar value with number `n`. -/
def ofCode (n : Int) : Option String :=
  if h : 0 ≤ n ∧ n.toNat.isValidChar then some (String.ofList [Char.ofNatAux n.toNat h.2]) else none

/-- The list of §1.9 with the elements of `vs`. -/
def listTerm : List Term → Term
  | [] => .const (.sym "nil")
  | v :: vs => .con "cons" [v, listTerm vs]

/-- One value at the `−` position. -/
def one (t : Term) : Option (List Term) := some [t]

/-- A test: `{()}` or nothing. -/
def test (c : Prop) [Decidable c] : Option (List Term) := if c then some [] else none

theorem one_length {t : Term} {w : List Term} (h : one t = some w) : w.length = 1 := by
  cases h; rfl

theorem map_length {α : Type} {o : Option α} {f : α → Term} {w : List Term}
    (h : o.map (fun a => [f a]) = some w) : w.length = 1 := by
  cases o with
  | none => cases h
  | some a => cases h; rfl

theorem test_length {c : Prop} [Decidable c] {w : List Term} (h : test c = some w) :
    w.length = 0 := by
  unfold test at h
  split at h
  · cases h; rfl
  · cases h

abbrev iT : Ty := .base .int
abbrev qT : Ty := .base .rat
abbrev sT : Ty := .base .string
/-- `⋄α` -/
abbrev aT : Ty := nfParam 0
/-- `set(⋄α)` -/
abbrev setT : Ty := .set (nfParam 0)
/-- `list(⋄α)` -/
abbrev listT : Ty := .data "list" [nfParam 0]

def intT (n : Int) : Term := .const (.int n)
def strT (s : String) : Term := .const (.str s)

section Table

variable (rank : Sym → Nat)

/-- **The table of §1.8**, without `member`, which has several completions (`member_ok`). -/
def rows : List (Sym × Row) :=
  [ ("int::add", .two rInt rInt iT iT [iT] (fun x y => one (intT (x + y))) (fun _ _ _ h => one_length h)),
    ("int::sub", .two rInt rInt iT iT [iT] (fun x y => one (intT (x - y))) (fun _ _ _ h => one_length h)),
    ("int::mul", .two rInt rInt iT iT [iT] (fun x y => one (intT (x * y))) (fun _ _ _ h => one_length h)),
    ("int::div", .two rInt rInt iT iT [iT]
      (fun x y => (if y = 0 then none else some (x.fdiv y)).map (fun z => [intT z])) (fun _ _ _ h => map_length h)),
    ("int::mod", .two rInt rInt iT iT [iT]
      (fun x y => (if y = 0 then none else some (x.fmod y)).map (fun z => [intT z])) (fun _ _ _ h => map_length h)),
    ("rat::add", .two rRat rRat qT qT [qT] (fun x y => one (ratTerm (x + y))) (fun _ _ _ h => one_length h)),
    ("rat::sub", .two rRat rRat qT qT [qT] (fun x y => one (ratTerm (x - y))) (fun _ _ _ h => one_length h)),
    ("rat::mul", .two rRat rRat qT qT [qT] (fun x y => one (ratTerm (x * y))) (fun _ _ _ h => one_length h)),
    ("rat::div", .two rRat rRat qT qT [qT]
      (fun x y => (if y = 0 then none else some (x / y)).map (fun z => [ratTerm z])) (fun _ _ _ h => map_length h)),
    ("rat::make", .two rInt rInt iT iT [qT]
      (fun n d => (if d = 0 then none else some ((n : Rat) / (d : Rat))).map (fun z => [ratTerm z]))
      (fun _ _ _ h => map_length h)),
    ("rat::num", .one rRat qT [iT] (fun x => one (intT x.num)) (fun _ _ h => one_length h)),
    ("rat::den", .one rRat qT [iT] (fun x => one (intT x.den)) (fun _ _ h => one_length h)),
    ("rat::of_int", .one rInt iT [qT] (fun x => one (ratTerm x)) (fun _ _ h => one_length h)),
    ("rat::floor", .one rRat qT [iT] (fun x => one (intT x.floor)) (fun _ _ h => one_length h)),
    ("ord::lt", .two rAny rAny aT aT [] (fun x y => test (Term.precB rank x y)) (fun _ _ _ h => test_length h)),
    ("ord::le", .two rAny rAny aT aT [] (fun x y => test (Term.precB rank x y ∨ x = y)) (fun _ _ _ h => test_length h)),
    ("ord::eq", .two rAny rAny aT aT [] (fun x y => test (x = y)) (fun _ _ _ h => test_length h)),
    ("ord::ne", .two rAny rAny aT aT [] (fun x y => test (x ≠ y)) (fun _ _ _ h => test_length h)),
    ("string::length", .one rStr sT [iT] (fun s => one (intT s.length)) (fun _ _ h => one_length h)),
    ("string::concat", .two rStr rStr sT sT [sT] (fun s s' => one (strT (s ++ s'))) (fun _ _ _ h => one_length h)),
    ("string::slice", .three rStr rInt rInt sT iT iT [sT]
      (fun s i n => (slice s i n).map (fun z => [strT z])) (fun _ _ _ _ h => map_length h)),
    ("string::code", .two rStr rInt sT iT [iT]
      (fun s i => (charAt s i).map (fun c => [intT c.toNat])) (fun _ _ _ h => map_length h)),
    ("string::of_code", .one rInt iT [sT] (fun n => (ofCode n).map (fun z => [strT z])) (fun _ _ h => map_length h)),
    ("string::of_int", .one rInt iT [sT] (fun n => one (strT (numeral n))) (fun _ _ h => one_length h)),
    ("string::to_int", .one rStr sT [iT] (fun s => (readInt s).map (fun z => [intT z])) (fun _ _ h => map_length h)),
    ("set::insert", .two rAny rSet aT setT [setT]
      (fun v vs => (setOf rank (v :: vs)).map (fun z => [.setv z])) (fun _ _ _ h => map_length h)),
    ("set::union", .two rSet rSet setT setT [setT]
      (fun vs ws => (setOf rank (vs ++ ws)).map (fun z => [.setv z])) (fun _ _ _ h => map_length h)),
    ("set::inter", .two rSet rSet setT setT [setT]
      (fun vs ws => (setOf rank (vs.filter (· ∈ ws))).map (fun z => [.setv z])) (fun _ _ _ h => map_length h)),
    ("set::diff", .two rSet rSet setT setT [setT]
      (fun vs ws => (setOf rank (vs.filter (· ∉ ws))).map (fun z => [.setv z])) (fun _ _ _ h => map_length h)),
    ("set::card", .one rSet setT [iT]
      (fun vs => (setOf rank vs).map (fun z => [intT z.length])) (fun _ _ h => map_length h)),
    ("set::min", .one rSet setT [aT] (fun vs => ((setOf rank vs).bind List.head?).map (fun z => [z]))
      (fun _ _ h => map_length h)),
    ("set::max", .one rSet setT [aT] (fun vs => ((setOf rank vs).bind List.getLast?).map (fun z => [z]))
      (fun _ _ h => map_length h)),
    ("set::to_list", .one rSet setT [listT] (fun vs => (setOf rank vs).map (fun z => [listTerm z]))
      (fun _ _ h => map_length h)) ]

/-! ### The types of the results -/

/-- The prelude type `list(α) = nil | cons(α, list(α))` (§1.9) is declared. -/
structure Decls.HasList (D : Decls) : Prop where
  nil : D.constOf "nil" = some "list"
  cons : ∃ α : TParam, α.nf = false ∧ D.dataParams "list" = some [α] ∧
    D.conSig "cons" = some ([.param α, .data "list" [.param α]], "list")
  only : ∀ g τs, D.conSig g = some (τs, "list") → g = "cons"

variable {D : Decls}

/-- `list(τ)` is name-free if `τ` is. -/
theorem Decls.HasList.nameFree (hL : D.HasList) {τ : Ty} (hτ : τ.NameFree D) :
    (Ty.data "list" [τ]).NameFree D := by
  intro h
  generalize e : Ty.data "list" [τ] = T at h
  induction h with
  | ch => cases e
  | fut => cases e
  | snd => cases e
  | rcv => cases e
  | msg => cases e
  | param _ => cases e
  | set _ _ => cases e
  | arg hm h₀ _ =>
    cases e
    simp only [List.mem_singleton] at hm
    subst hm
    exact hτ h₀
  | @data δ g τs πs targs τ' hg hp _ hm h₀ ih =>
    cases e
    obtain ⟨α, _, hp', hg'⟩ := hL.cons
    have := hL.only g τs hg
    subst this
    rw [hg'] at hg
    cases hg
    rw [hp'] at hp
    cases hp
    have e₁ : (Ty.param α).isubst (instOf [α] [τ]) = τ := by simp [Ty.isubst, instOf]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · rw [e₁] at h₀
      exact hτ h₀
    · refine ih ?_
      simp [Ty.isubst, Ty.isubstL, instOf]

theorem ratTerm_typed (Δ : NCtx) (Γ : Ctx) (q : Rat) : HasTy D Δ Γ (ratTerm q) (.base .rat) := by
  unfold ratTerm
  split
  · exact .const .intRat
  · rename_i h
    exact .const (.rat h)

/-- The list of the elements has the type `list(τ)`. -/
theorem listTerm_typed (hL : D.HasList) {τ : Ty} (hτ : τ.NameFree D) (Δ : NCtx) :
    ∀ vs : List Term, (∀ v, v ∈ vs → HasTy D Δ Ctx.empty v τ) →
      HasTy D Δ Ctx.empty (listTerm vs) (.data "list" [τ]) := by
  obtain ⟨α, hα, hp, hc⟩ := hL.cons
  have hs : InstSubst D (instOf [α] [τ]) := by
    intro π hπ
    unfold instOf
    split
    · exact hτ
    · exact Ty.NameFree.param D hπ
  intro vs
  induction vs with
  | nil => exact fun _ => .const (.sym hL.nil hp rfl hs)
  | cons v vs ih =>
    intro h
    refine .con ⟨_, [α], hc, hp, rfl, hs, rfl⟩ rfl ?_
    intro p hm
    have e₁ : (Ty.param α).isubst (instOf [α] [τ]) = τ := by simp [Ty.isubst, instOf]
    have e₂ : (Ty.data "list" [.param α]).isubst (instOf [α] [τ]) = .data "list" [τ] := by
      simp [Ty.isubst, Ty.isubstL, instOf]
    simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_left, e₁, e₂,
      List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact h v List.mem_cons_self
    · exact ih (fun w hw => h w (List.mem_cons_of_mem _ hw))

/-! ### Every row satisfies the conditions -/

theorem pick_outs (s : Inst) (outs : List Ty) :
    pick .inp ((outs.map (fun σ => (IO.out, σ))).map Prod.fst)
        (((outs.map (fun σ => (IO.out, σ))).map (fun e => (e.1, e.2.isubst s))).map Prod.snd) = [] ∧
      pick .out ((outs.map (fun σ => (IO.out, σ))).map Prod.fst)
        (((outs.map (fun σ => (IO.out, σ))).map (fun e => (e.1, e.2.isubst s))).map Prod.snd) =
        outs.map (Ty.isubst s) := by
  induction outs with
  | nil => exact ⟨rfl, rfl⟩
  | cons σ outs ih => exact ⟨by simpa [pick] using ih.1, by simpa [pick] using ih.2⟩

/-- The types of a schema are name-free in every instance. -/
def FreeTys (D : Decls) (τs : List Ty) : Prop :=
  ∀ s, InstSubst D s → ∀ τ, τ ∈ τs → (τ.isubst s).NameFree D

theorem Row.one_typed {A : Reader} {τ : Ty} {outs : List Ty} {f : A.α → Option (List Term)}
    {h : ∀ a w, f a = some w → w.length = outs.length} (hf : FreeTys D (τ :: outs))
    (ht : ∀ s, InstSubst D s → ∀ (Δ : NCtx) a w, f a = some w →
      HasTy D Δ Ctx.empty (A.give a) (τ.isubst s) → TyL D Δ Ctx.empty w (outs.map (Ty.isubst s))) :
    (Row.one A τ outs f h).Typed D where
  nameFree := by
    rintro sig ⟨s, hs, rfl⟩ e he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    refine hf s hs e₀.2 ?_
    rcases List.mem_cons.mp he₀ with rfl | he₀
    · exact List.mem_cons_self
    · obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp he₀
      exact List.mem_cons_of_mem _ hσ
  typed := by
    intro s hs Δ a w hw hv
    have hp := pick_outs s outs
    simp only [Row.one, Schema.modes, Schema.inst, List.map_cons, pick, reduceIte, hp.1] at hv
    simp only [Row.one, Schema.modes, Schema.inst, List.map_cons, pick, reduceCtorEq, ite_false, hp.2]
    cases hv with
    | cons h₁ _ => exact ht s hs Δ a w hw h₁

theorem Row.two_typed {A B : Reader} {τ σ : Ty} {outs : List Ty}
    {f : A.α → B.α → Option (List Term)}
    {h : ∀ a b w, f a b = some w → w.length = outs.length} (hf : FreeTys D (τ :: σ :: outs))
    (ht : ∀ s, InstSubst D s → ∀ (Δ : NCtx) a b w, f a b = some w →
      HasTy D Δ Ctx.empty (A.give a) (τ.isubst s) → HasTy D Δ Ctx.empty (B.give b) (σ.isubst s) →
      TyL D Δ Ctx.empty w (outs.map (Ty.isubst s))) :
    (Row.two A B τ σ outs f h).Typed D where
  nameFree := by
    rintro sig ⟨s, hs, rfl⟩ e he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    refine hf s hs e₀.2 ?_
    rcases List.mem_cons.mp he₀ with rfl | he₀
    · exact List.mem_cons_self
    · rcases List.mem_cons.mp he₀ with rfl | he₀
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp he₀
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hσ)
  typed := by
    intro s hs Δ a w hw hv
    have hp := pick_outs s outs
    simp only [Row.two, Schema.modes, Schema.inst, List.map_cons, pick, reduceIte, hp.1] at hv
    simp only [Row.two, Schema.modes, Schema.inst, List.map_cons, pick, reduceCtorEq, ite_false, hp.2]
    cases hv with
    | cons h₁ hv =>
      cases hv with
      | cons h₂ _ => exact ht s hs Δ a.1 a.2 w hw h₁ h₂

theorem Row.three_typed {A B C : Reader} {τ σ ρ : Ty} {outs : List Ty}
    {f : A.α → B.α → C.α → Option (List Term)}
    {h : ∀ a b c w, f a b c = some w → w.length = outs.length} (hf : FreeTys D (τ :: σ :: ρ :: outs))
    (ht : ∀ s, InstSubst D s → ∀ (Δ : NCtx) a b c w, f a b c = some w →
      TyL D Δ Ctx.empty w (outs.map (Ty.isubst s))) :
    (Row.three A B C τ σ ρ outs f h).Typed D where
  nameFree := by
    rintro sig ⟨s, hs, rfl⟩ e he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    refine hf s hs e₀.2 ?_
    rcases List.mem_cons.mp he₀ with rfl | he₀
    · exact List.mem_cons_self
    · rcases List.mem_cons.mp he₀ with rfl | he₀
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp he₀ with rfl | he₀
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp he₀
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hσ))
  typed := by
    intro s hs Δ a w hw _
    have hp := pick_outs s outs
    simp only [Row.three, Schema.modes, Schema.inst, List.map_cons, pick, reduceCtorEq, ite_false, hp.2]
    exact ht s hs Δ a.1 a.2.1 a.2.2 w hw

/-- The types of the table are name-free in every instance. -/
theorem freeTys (hL : D.HasList) {τs : List Ty}
    (h : ∀ τ, τ ∈ τs → τ = iT ∨ τ = qT ∨ τ = sT ∨ τ = aT ∨ τ = setT ∨ τ = listT) :
    FreeTys D τs := by
  intro s hs τ hτ
  have ha : (aT.isubst s).NameFree D := hs _ rfl
  rcases h τ hτ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Ty.NameFree.base D .int
  · exact Ty.NameFree.base D .rat
  · exact Ty.NameFree.base D .string
  · exact ha
  · exact ha.set
  · exact hL.nameFree ha

theorem setv_typed {Δ : NCtx} {Γ : Ctx} {vs : List Term} {τ : Ty}
    (h : HasTy D Δ Γ (.setv vs) (.set τ)) :
    (∀ v, v ∈ vs → HasTy D Δ Ctx.empty v τ) ∧ τ.NameFree D := by
  cases h with | set h₁ h₂ => exact ⟨h₁, h₂⟩

theorem of_map {α β : Type _} {o : Option α} {f : α → β} {w : β} (h : o.map f = some w) :
    ∃ a, o = some a ∧ w = f a := by
  cases o with
  | none => cases h
  | some a => cases h; exact ⟨a, rfl, rfl⟩

/-- **Every row has name-free types, and its result has them.** -/
theorem rows_typed (hL : D.HasList) : ∀ e, e ∈ rows rank → e.2.Typed D := by
  have hi : ∀ (Δ : NCtx) n, TyL D Δ Ctx.empty [intT n] [iT] := fun _ _ => .cons (.const .int) .nil
  have hq : ∀ (Δ : NCtx) q, TyL D Δ Ctx.empty [ratTerm q] [qT] :=
    fun Δ q => .cons (ratTerm_typed Δ _ q) .nil
  have hs : ∀ (Δ : NCtx) s, TyL D Δ Ctx.empty [strT s] [sT] := fun _ _ => .cons (.const .str) .nil
  intro e he
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at he
  have hset : ∀ {Δ : NCtx} {τ : Ty} {l ws : List Term}, τ.NameFree D → setOf rank l = some ws →
      (∀ v, v ∈ l → HasTy D Δ Ctx.empty v τ) → TyL D Δ Ctx.empty [.setv ws] [.set τ] :=
    fun hn h hl => .cons (.set (fun v hv => hl v (((setOf_iff.mp h).2 v).mp hv)) hn) .nil
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl
  -- int::add to int::mod
  · dsimp only
    refine Row.two_typed (freeTys hL (by simp)) (fun _ _ Δ _ _ _ h _ _ => by cases h; exact hi Δ _)
  · dsimp only
    refine Row.two_typed (freeTys hL (by simp)) (fun _ _ Δ _ _ _ h _ _ => by cases h; exact hi Δ _)
  · dsimp only
    refine Row.two_typed (freeTys hL (by simp)) (fun _ _ Δ _ _ _ h _ _ => by cases h; exact hi Δ _)
  · dsimp only
    refine Row.two_typed (freeTys hL (by simp)) (fun _ _ Δ _ _ _ h _ _ => by
      obtain ⟨_, _, rfl⟩ := of_map h; exact hi Δ _)
  · dsimp only
    refine Row.two_typed (freeTys hL (by simp)) (fun _ _ Δ _ _ _ h _ _ => by
      obtain ⟨_, _, rfl⟩ := of_map h; exact hi Δ _)
  -- rat::add to rat::floor
  · dsimp only
    refine Row.two_typed (freeTys hL (by simp)) (fun _ _ Δ _ _ _ h _ _ => by cases h; exact hq Δ _)
  · dsimp only
    refine Row.two_typed (freeTys hL (by simp)) (fun _ _ Δ _ _ _ h _ _ => by cases h; exact hq Δ _)
  · dsimp only
    refine Row.two_typed (freeTys hL (by simp)) (fun _ _ Δ _ _ _ h _ _ => by cases h; exact hq Δ _)
  · dsimp only
    refine Row.two_typed (freeTys hL (by simp)) (fun _ _ Δ _ _ _ h _ _ => by
      obtain ⟨_, _, rfl⟩ := of_map h; exact hq Δ _)
  · dsimp only
    refine Row.two_typed (freeTys hL (by simp)) (fun _ _ Δ _ _ _ h _ _ => by
      obtain ⟨_, _, rfl⟩ := of_map h; exact hq Δ _)
  · dsimp only
    refine Row.one_typed (freeTys hL (by simp)) (fun _ _ Δ _ _ h _ => by cases h; exact hi Δ _)
  · dsimp only
    refine Row.one_typed (freeTys hL (by simp)) (fun _ _ Δ _ _ h _ => by cases h; exact hi Δ _)
  · dsimp only
    refine Row.one_typed (freeTys hL (by simp)) (fun _ _ Δ _ _ h _ => by cases h; exact hq Δ _)
  · dsimp only
    refine Row.one_typed (freeTys hL (by simp)) (fun _ _ Δ _ _ h _ => by cases h; exact hi Δ _)
  -- ord::lt, le, eq, ne
  · dsimp only
    refine Row.two_typed (freeTys hL (by simp)) (fun _ _ Δ _ _ _ h _ _ => by
      unfold test at h; split at h <;> cases h; exact .nil)
  · dsimp only
    refine Row.two_typed (freeTys hL (by simp)) (fun _ _ Δ _ _ _ h _ _ => by
      unfold test at h; split at h <;> cases h; exact .nil)
  · dsimp only
    refine Row.two_typed (freeTys hL (by simp)) (fun _ _ Δ _ _ _ h _ _ => by
      unfold test at h; split at h <;> cases h; exact .nil)
  · dsimp only
    refine Row.two_typed (freeTys hL (by simp)) (fun _ _ Δ _ _ _ h _ _ => by
      unfold test at h; split at h <;> cases h; exact .nil)
  -- string::length to string::to_int
  · dsimp only
    refine Row.one_typed (freeTys hL (by simp)) (fun _ _ Δ _ _ h _ => by cases h; exact hi Δ _)
  · dsimp only
    refine Row.two_typed (freeTys hL (by simp)) (fun _ _ Δ _ _ _ h _ _ => by cases h; exact hs Δ _)
  · dsimp only
    refine Row.three_typed (freeTys hL (by simp)) (fun _ _ Δ _ _ _ _ h => by
      obtain ⟨_, _, rfl⟩ := of_map h; exact hs Δ _)
  · dsimp only
    refine Row.two_typed (freeTys hL (by simp)) (fun _ _ Δ _ _ _ h _ _ => by
      obtain ⟨_, _, rfl⟩ := of_map h; exact hi Δ _)
  · dsimp only
    refine Row.one_typed (freeTys hL (by simp)) (fun _ _ Δ _ _ h _ => by
      obtain ⟨_, _, rfl⟩ := of_map h; exact hs Δ _)
  · dsimp only
    refine Row.one_typed (freeTys hL (by simp)) (fun _ _ Δ _ _ h _ => by cases h; exact hs Δ _)
  · dsimp only
    refine Row.one_typed (freeTys hL (by simp)) (fun _ _ Δ _ _ h _ => by
      obtain ⟨_, _, rfl⟩ := of_map h; exact hi Δ _)
  -- set::insert, union, inter, diff
  · dsimp only
    refine Row.two_typed (freeTys hL (by simp)) (fun s hs' Δ v vs w h h₁ h₂ => by
      obtain ⟨ws, hw, rfl⟩ := of_map h
      have h₂ := setv_typed h₂
      exact hset h₂.2 hw (fun u hu => by
        rcases List.mem_cons.mp hu with rfl | hu
        · exact h₁
        · exact h₂.1 u hu))
  · dsimp only
    refine Row.two_typed (freeTys hL (by simp)) (fun s hs' Δ vs us w h h₁ h₂ => by
      obtain ⟨ws, hw, rfl⟩ := of_map h
      have h₁ := setv_typed h₁
      have h₂ := setv_typed h₂
      exact hset h₂.2 hw (fun u hu => (List.mem_append.mp hu).elim (h₁.1 u) (h₂.1 u)))
  · dsimp only
    refine Row.two_typed (freeTys hL (by simp)) (fun s hs' Δ vs us w h h₁ _ => by
      obtain ⟨ws, hw, rfl⟩ := of_map h
      have h₁ := setv_typed h₁
      exact hset h₁.2 hw (fun u hu => h₁.1 u (List.mem_filter.mp hu).1))
  · dsimp only
    refine Row.two_typed (freeTys hL (by simp)) (fun s hs' Δ vs us w h h₁ _ => by
      obtain ⟨ws, hw, rfl⟩ := of_map h
      have h₁ := setv_typed h₁
      exact hset h₁.2 hw (fun u hu => h₁.1 u (List.mem_filter.mp hu).1))
  -- set::card, min, max, to_list
  · dsimp only
    refine Row.one_typed (freeTys hL (by simp)) (fun _ _ Δ _ _ h _ => by
      obtain ⟨_, _, rfl⟩ := of_map h; exact hi Δ _)
  · dsimp only
    refine Row.one_typed (freeTys hL (by simp)) (fun s _ Δ vs w h h₁ => by
      obtain ⟨v, hv, rfl⟩ := of_map h
      obtain ⟨ws, hw, hv⟩ := Option.bind_eq_some_iff.mp hv
      exact .cons ((setv_typed h₁).1 v (((setOf_iff.mp hw).2 v).mp (List.mem_of_head? hv))) .nil)
  · dsimp only
    refine Row.one_typed (freeTys hL (by simp)) (fun s _ Δ vs w h h₁ => by
      obtain ⟨v, hv, rfl⟩ := of_map h
      obtain ⟨ws, hw, hv⟩ := Option.bind_eq_some_iff.mp hv
      exact .cons ((setv_typed h₁).1 v (((setOf_iff.mp hw).2 v).mp (List.mem_of_getLast? hv))) .nil)
  · dsimp only
    refine Row.one_typed (freeTys hL (by simp)) (fun s _ Δ vs w h h₁ => by
      obtain ⟨ws, hw, rfl⟩ := of_map h
      have h₁ := setv_typed h₁
      exact .cons (listTerm_typed hL h₁.2 Δ ws
        (fun v hv => h₁.1 v (((setOf_iff.mp hw).2 v).mp hv))) .nil)

/-! ### Values give values -/

theorem varsL_nil_iff {ts : List Term} : Term.varsL ts = [] ↔ ∀ t, t ∈ ts → t.vars = [] := by
  constructor
  · intro h t ht
    refine List.eq_nil_iff_forall_not_mem.mpr (fun x hx => ?_)
    have : x ∈ Term.varsL ts := Term.mem_varsL.mpr ⟨t, ht, hx⟩
    rw [h] at this
    cases this
  · intro h
    refine List.eq_nil_iff_forall_not_mem.mpr (fun x hx => ?_)
    obtain ⟨t, ht, hx⟩ := Term.mem_varsL.mp hx
    rw [h t ht] at hx
    cases hx

theorem ratTerm_vars (q : Rat) : (ratTerm q).vars = [] := by
  unfold ratTerm
  split <;> rfl

theorem listTerm_vars : ∀ {vs : List Term}, (∀ v, v ∈ vs → v.vars = []) → (listTerm vs).vars = []
  | [], _ => rfl
  | v :: vs, h => by
    show Term.varsL [v, listTerm vs] = []
    exact varsL_nil_iff.mpr (fun t ht => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact h t List.mem_cons_self
      · exact listTerm_vars (fun w hw => h w (List.mem_cons_of_mem _ hw)))

/-- **Where the inputs have no variable, the result has none.** -/
theorem rows_ground : ∀ e, e ∈ rows rank → ∀ a w, e.2.out a = some w →
    Term.varsL (e.2.give a) = [] → Term.varsL w = [] := by
  intro e he
  have hone : ∀ {t : Term} {w : List Term}, t.vars = [] → one t = some w → Term.varsL w = [] := by
    intro t w ht h
    cases h
    exact varsL_nil_iff.mpr (fun u hu => by rw [List.mem_singleton.mp hu]; exact ht)
  have hmap : ∀ {α : Type} {o : Option α} {f : α → Term} {w : List Term}, (∀ a, o = some a → (f a).vars = []) →
      o.map (fun a => [f a]) = some w → Term.varsL w = [] := by
    intro α o f w ht h
    obtain ⟨a, ha, rfl⟩ := of_map h
    exact varsL_nil_iff.mpr (fun u hu => by rw [List.mem_singleton.mp hu]; exact ht a ha)
  have htest : ∀ {c : Prop} [Decidable c] {w : List Term}, test c = some w → Term.varsL w = [] := by
    intro c _ w h
    unfold test at h
    split at h <;> cases h
    rfl
  have hset : ∀ {l ws : List Term}, setOf rank l = some ws → (∀ v, v ∈ l → v.vars = []) →
      ∀ v, v ∈ ws → v.vars = [] := fun h hl v hv => hl v (((setOf_iff.mp h).2 v).mp hv)
  have hel : ∀ {vs : List Term}, (Term.setv vs).vars = [] → ∀ v, v ∈ vs → v.vars = [] :=
    fun h => varsL_nil_iff.mp h
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> intro a w h hg <;> have hg' := varsL_nil_iff.mp hg <;>
    first
    | exact hone rfl h
    | exact hone (ratTerm_vars _) h
    | exact htest h
    | exact hmap (fun _ _ => rfl) h
    | exact hmap (fun _ _ => ratTerm_vars _) h
    | skip
  · refine hmap (f := Term.setv) (fun ws hw => varsL_nil_iff.mpr (hset hw (fun v hv => ?_))) h
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hg' _ List.mem_cons_self
    · exact hel (hg' (.setv a.2) (List.mem_cons_of_mem _ List.mem_cons_self)) v hv
  · refine hmap (f := Term.setv) (fun ws hw => varsL_nil_iff.mpr (hset hw (fun v hv => ?_))) h
    rcases List.mem_append.mp hv with hv | hv
    · exact hel (hg' (.setv a.1) List.mem_cons_self) v hv
    · exact hel (hg' (.setv a.2) (List.mem_cons_of_mem _ List.mem_cons_self)) v hv
  · exact hmap (f := Term.setv) (fun ws hw => varsL_nil_iff.mpr (hset hw (fun v hv =>
      hel (hg' (.setv a.1) List.mem_cons_self) v (List.mem_filter.mp hv).1))) h
  · exact hmap (f := Term.setv) (fun ws hw => varsL_nil_iff.mpr (hset hw (fun v hv =>
      hel (hg' (.setv a.1) List.mem_cons_self) v (List.mem_filter.mp hv).1))) h
  · refine hmap (fun v hv => ?_) h
    obtain ⟨ws, hw, hv⟩ := Option.bind_eq_some_iff.mp hv
    exact hset hw (hel (hg' (.setv a) List.mem_cons_self)) v (List.mem_of_head? hv)
  · refine hmap (fun v hv => ?_) h
    obtain ⟨ws, hw, hv⟩ := Option.bind_eq_some_iff.mp hv
    exact hset hw (hel (hg' (.setv a) List.mem_cons_self)) v (List.mem_of_getLast? hv)
  · exact hmap (fun ws hw => listTerm_vars (hset hw (hel (hg' (.setv a) List.mem_cons_self)))) h

/-! ### The table of a program -/

/-- The schema of a built-in. -/
def tableSig (b : Sym) : Option Schema :=
  if b = "member" then some memberSchema else ((rows rank).lookup b).map Row.schema

/-- `⟦b⟧`: tuples of values, so without variables. -/
def tableInterp (b : Sym) (tup : List Term) : Prop :=
  Term.varsL tup = [] ∧
    if b = "member" then memberInterp tup
    else match (rows rank).lookup b with | some r => r.meaning tup | none => False

/-- `C_b(v̄)`, computed. -/
def tableRun (b : Sym) (vin : List Term) : List (List Term) :=
  if Term.varsL vin = [] then
    if b = "member" then memberCompletions vin
    else match (rows rank).lookup b with | some r => r.run vin | none => []
  else []

/-- The conditions survive the restriction to values, if values give values. -/
theorem BuiltinOk.onValues {P Q : Program} {b : Sym} {sch : Schema} (h : BuiltinOk P b sch)
    (hD : Q.D = P.D) (hlt : Q.lt = P.lt)
    (hi : ∀ tup, Q.interp b tup ↔ Term.varsL tup = [] ∧ P.interp b tup)
    (hc : ∀ vin, Q.completions b vin = if Term.varsL vin = [] then P.completions b vin else [])
    (hg : ∀ vin wout, Term.varsL vin = [] → wout ∈ P.completions b vin → Term.varsL wout = [])
    (hw : ∀ tup : List Term, tup.length = sch.length → Term.varsL (pick .inp sch.modes tup) = [] →
      Term.varsL (pick .out sch.modes tup) = [] → Term.varsL tup = [])
    (hw' : ∀ tup : List Term, Term.varsL tup = [] → Term.varsL (pick .inp sch.modes tup) = []) :
    BuiltinOk Q b sch where
  nameFree := by rw [hD]; exact h.nameFree
  complete := by
    intro vin wout
    rw [hc]
    constructor
    · intro hm
      split at hm
      · rename_i hv
        obtain ⟨tup, h₁, h₂, h₃, h₄⟩ := (h.complete vin wout).mp hm
        refine ⟨tup, (hi tup).mpr ⟨hw tup h₂ (by rw [h₃]; exact hv) (by rw [h₄]; exact hg vin wout hv hm), h₁⟩,
          h₂, h₃, h₄⟩
      · cases hm
    · rintro ⟨tup, h₁, h₂, h₃, h₄⟩
      obtain ⟨h₀, h₁⟩ := (hi tup).mp h₁
      have hv : Term.varsL vin = [] := by rw [← h₃]; exact hw' tup h₀
      rw [ite_eq_left hv]
      exact (h.complete vin wout).mpr ⟨tup, h₁, h₂, h₃, h₄⟩
  sorted := by
    intro vin hv
    rw [hc, hlt]
    split
    · refine h.sorted vin (fun v hv' => ?_)
      have hval := hv v hv'
      clear hv hv'
      induction hval with
      | const => exact .const
      | name => exact .name
      | con _ ih => exact .con ih
      | setv hs _ ih => exact .setv (by unfold Program.canonical at hs ⊢; rwa [hlt] at hs) ih
    · exact List.Pairwise.nil
  typed := by
    rw [hD]
    intro sig hsig Δ vin wout hv hm
    rw [hc] at hm
    split at hm
    · exact h.typed sig hsig Δ vin wout hv hm
    · cases hm

theorem pick_vars {m : IO} : ∀ {ms : List IO} {tup : List Term}, Term.varsL tup = [] →
    Term.varsL (pick m ms tup) = []
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | m' :: ms, t :: tup, h => by
    have h' := varsL_nil_iff.mp h
    have ih := pick_vars (m := m) (ms := ms) (varsL_nil_iff.mpr (fun u hu => h' u (List.mem_cons_of_mem _ hu)))
    unfold pick
    split
    · exact varsL_nil_iff.mpr (fun u hu => by
        rcases List.mem_cons.mp hu with rfl | hu
        · exact h' _ List.mem_cons_self
        · exact varsL_nil_iff.mp ih u hu)
    · exact ih

theorem vars_of_picks : ∀ {ms : List IO} {tup : List Term}, tup.length = ms.length →
    Term.varsL (pick .inp ms tup) = [] → Term.varsL (pick .out ms tup) = [] → Term.varsL tup = []
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h
  | m :: ms, t :: tup, hl, h₁, h₂ => by
    have hl' : tup.length = ms.length := by simpa using hl
    have key : t.vars = [] ∧ Term.varsL tup = [] := by
      cases m with
      | inp =>
        simp only [pick, reduceIte, reduceCtorEq] at h₁ h₂
        have h₁' := varsL_nil_iff.mp h₁
        exact ⟨h₁' t List.mem_cons_self,
          vars_of_picks hl' (varsL_nil_iff.mpr (fun u hu => h₁' u (List.mem_cons_of_mem _ hu))) h₂⟩
      | out =>
        simp only [pick, reduceIte, reduceCtorEq] at h₁ h₂
        have h₂' := varsL_nil_iff.mp h₂
        exact ⟨h₂' t List.mem_cons_self,
          vars_of_picks hl' h₁ (varsL_nil_iff.mpr (fun u hu => h₂' u (List.mem_cons_of_mem _ hu)))⟩
    exact varsL_nil_iff.mpr (fun u hu => by
      rcases List.mem_cons.mp hu with rfl | hu
      · exact key.1
      · exact varsL_nil_iff.mp key.2 u hu)

/-- The built-ins of the program are those of §1.8, and its order is that of §1.2. -/
structure Program.Standard (P : Program) (rank : Sym → Nat) : Prop where
  lt : ∀ v w, P.lt v w ↔ Term.Prec rank v w
  sig : ∀ b, P.D.builtinSig b = tableSig rank b
  interp : ∀ b tup, P.interp b tup ↔ tableInterp rank b tup
  completions : ∀ b vin, P.completions b vin = tableRun rank b vin
  list : P.D.HasList

theorem lookup_mem {α : Type _} {b : Sym} {r : α} : ∀ {l : List (Sym × α)},
    l.lookup b = some r → (b, r) ∈ l
  | [], h => by cases h
  | (c, r') :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i e
      cases h
      rw [eq_of_beq e]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem h)

/-- **The table of §1.8 satisfies (B1) to (B4)**, all of its rows, in every program that has it. -/
theorem table_ok {P : Program} (h : P.Standard rank) : BuiltinsOk P := by
  intro b sch hb
  rw [h.sig b] at hb
  unfold tableSig at hb
  by_cases hm : b = "member"
  · rw [ite_eq_left hm] at hb
    cases hb
    refine BuiltinOk.onValues (P := { P with interp := fun _ => memberInterp, completions := fun _ => memberCompletions })
      (member_ok rfl rfl) rfl rfl (fun tup => by rw [h.interp]; simp [tableInterp, hm])
      (fun vin => by rw [h.completions]; simp [tableRun, hm]) ?_
      (fun tup hl => vars_of_picks (by rw [hl]; rfl)) (fun tup => pick_vars)
    intro vin wout hv hw
    obtain ⟨v, vs, rfl, hv', rfl⟩ := memberCompletions_mem.mp hw
    have := varsL_nil_iff.mp (varsL_nil_iff.mp hv (.setv vs) List.mem_cons_self) v hv'
    exact varsL_nil_iff.mpr (fun u hu => by rw [List.mem_singleton.mp hu]; exact this)
  · rw [ite_eq_right hm] at hb
    obtain ⟨r, hr, rfl⟩ := of_map hb
    refine BuiltinOk.onValues (P := { P with interp := fun _ => r.meaning, completions := fun _ => r.run })
      (r.ok (rows_typed rank h.list _ (lookup_mem hr)) rfl rfl) rfl rfl
      (fun tup => by rw [h.interp]; simp [tableInterp, hm, hr])
      (fun vin => by rw [h.completions]; simp [tableRun, hm, hr]) ?_
      (fun tup hl => vars_of_picks (by rw [hl]; simp [Schema.modes])) (fun tup => pick_vars)
    intro vin wout hv hw
    have hw : wout ∈ r.run vin := hw
    unfold Row.run at hw
    split at hw
    · rename_i a ha
      have hw' : r.out a = some wout := by simpa using hw
      exact rows_ground rank _ (lookup_mem hr) a wout hw' (by
        have := (r.read_iff vin a).mp ha
        rw [← this]; exact hv)
    · cases hw

/-- The interpretations hold values only. -/
theorem Program.Standard.ground {P : Program} (h : P.Standard rank) (b : Sym) (tup : List Term)
    (ht : P.interp b tup) : Term.varsL tup = [] := ((h.interp b tup).mp ht).1

/-! ### What the computed rows mean, in the words of §1.8

The rows are short, and some lean on functions of Lean's library. These theorems say of them what the
specification says. -/

/-- *Division is floored*: `x = y · (x div y) + (x mod y)`, and the remainder is zero or has the sign
of the divisor. -/
theorem div_mod (x y : Int) :
    x = y * x.fdiv y + x.fmod y ∧ (0 < y → 0 ≤ x.fmod y ∧ x.fmod y < y) ∧
      (y < 0 → y < x.fmod y ∧ x.fmod y ≤ 0) := by
  refine ⟨(Int.mul_fdiv_add_fmod x y).symm,
    fun h => ⟨Int.fmod_nonneg_of_pos x h, Int.fmod_lt_of_pos x h⟩, fun h => ?_⟩
  have h' : 0 < -y := by omega
  have h₁ := Int.fmod_nonneg_of_pos (-x) h'
  have h₂ := Int.fmod_lt_of_pos (-x) h'
  rw [Int.neg_fmod_neg] at h₁ h₂
  omega

/-- *`rat::make` of `rat::num(q)` and `rat::den(q)` is `q`.* -/
theorem make_num_den (q : Rat) : ((q.num : Int) : Rat) / ((q.den : Int) : Rat) = q := by
  rw [← Rat.divInt_eq_div]
  exact Rat.num_divInt_den q

/-- *`string::to_int` is a left inverse of `string::of_int`.* -/
theorem readInt_numeral (n : Int) : readInt (numeral n) = some n := by
  have hd : ∀ m : Nat, digitsVal (Nat.toDigits 10 m) = some m := by
    intro m
    unfold digitsVal
    have h₁ : Nat.toDigits 10 m ≠ [] := Nat.toDigits_ne_nil
    have h₂ : (Nat.toDigits 10 m).all Char.isDigit = true :=
      List.all_eq_true.mpr (fun c hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc)
    rw [ite_eq_left ⟨h₁, h₂⟩, Nat.ofDigitChars_toDigits (by decide) (by decide)]
  unfold readInt numeral
  rw [String.toList_ofList]
  by_cases hn : n < 0
  · rw [ite_eq_left hn]
    simp only [hd]
    exact congrArg some (show -((n.natAbs : Nat) : Int) = n by omega)
  · rw [ite_eq_right hn]
    split
    · rename_i cs h
      have hm : '-' ∈ Nat.toDigits 10 n.natAbs := by rw [h]; exact List.mem_cons_self
      exact absurd (Nat.isDigit_of_mem_toDigits (by decide) (by decide) hm) (by decide)
    · rw [hd]
      exact congrArg some (show ((n.natAbs : Nat) : Int) = n by omega)

/-- *`0 ≤ i`, `0 ≤ n` and `i + n ≤ |s|`*: then the `n` scalar values from position `i`. -/
theorem slice_iff (s z : String) (i n : Int) :
    slice s i n = some z ↔ 0 ≤ i ∧ 0 ≤ n ∧ i + n ≤ s.length ∧ (z.length : Int) = n ∧
      ∀ k : Nat, k < z.length → z.toList[k]? = s.toList[i.toNat + k]? := by
  have hl : s.toList.length = s.length := String.length_toList
  unfold slice
  constructor
  · intro h
    split at h
    · rename_i hc
      cases h
      have hz : (String.ofList ((s.toList.drop i.toNat).take n.toNat)).length = n.toNat := by
        rw [← String.length_toList, String.toList_ofList, List.length_take, List.length_drop]
        omega
      refine ⟨hc.1, hc.2.1, hc.2.2, by omega, fun k hk => ?_⟩
      rw [String.toList_ofList, List.getElem?_take_of_lt (by omega), List.getElem?_drop]
    · cases h
  · rintro ⟨hi, hn, hb, hz, hk⟩
    rw [ite_eq_left ⟨hi, hn, hb⟩]
    refine congrArg some ?_
    rw [← String.ofList_toList (s := z)]
    refine congrArg String.ofList (List.ext_getElem? (fun k => ?_))
    have hlz : z.toList.length = z.length := String.length_toList
    by_cases h : k < z.length
    · rw [hk k h, List.getElem?_take_of_lt (by omega), List.getElem?_drop]
    · rw [List.getElem?_eq_none (by rw [List.length_take]; omega), List.getElem?_eq_none (by omega)]

/-- *The `≺`-least element.* -/
theorem min_iff (vs : List Term) (v : Term) (hc : vs.Pairwise (Term.Prec rank)) :
    (setOf rank vs).bind List.head? = some v ↔ v ∈ vs ∧ ∀ w, w ∈ vs → v = w ∨ Term.Prec rank v w := by
  have hs : setOf rank vs = some vs := setOf_iff.mpr ⟨hc, fun _ => Iff.rfl⟩
  rw [hs]
  cases vs with
  | nil => simp
  | cons x xs =>
    have h := List.pairwise_cons.mp hc
    constructor
    · intro e
      cases e
      exact ⟨List.mem_cons_self, fun w hw => (List.mem_cons.mp hw).imp Eq.symm (h.1 w)⟩
    · rintro ⟨hv, hm⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · rfl
      · rcases hm x List.mem_cons_self with rfl | hl
        · rfl
        · exact absurd (Term.Prec.trans v (h.1 v hv) hl) (Term.Prec.irrefl x)

/-- *All results are set values*: canonical order, no duplicates, and the elements of §1.8. -/
theorem union_iff (vs us ws : List Term) :
    setOf rank (vs ++ us) = some ws ↔
      ws.Pairwise (Term.Prec rank) ∧ ∀ v, v ∈ ws ↔ v ∈ vs ∨ v ∈ us := by
  simp [setOf_iff]
theorem inter_iff (vs us ws : List Term) :
    setOf rank (vs.filter (· ∈ us)) = some ws ↔
      ws.Pairwise (Term.Prec rank) ∧ ∀ v, v ∈ ws ↔ v ∈ vs ∧ v ∈ us := by
  simp [setOf_iff]
theorem diff_iff (vs us ws : List Term) :
    setOf rank (vs.filter (· ∉ us)) = some ws ↔
      ws.Pairwise (Term.Prec rank) ∧ ∀ v, v ∈ ws ↔ v ∈ vs ∧ v ∉ us := by
  simp [setOf_iff]

end Table

end StreamLog
