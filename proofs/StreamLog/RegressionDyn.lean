/-
StreamLog v0.10.1, §4.5: the regression cases that concern the dynamic layer, as
tests of the definitions of `Dynamic.lean` and `ConfigTyping.lean`. They come
before every proof about search and steps in the import order.

Encoded here: R7, R8, R12, R13, R15, R16, R19 (through the `loop` example of
§4.1), R20, R21, R23, R24, R25. R19 itself is a statement about decidability
and is not a statement of this object language; what is checked is the fact
it rests on: a status with an empty stack is not a prefix of a traversal that
never empties its stack, and the witness of a status is the traversal prefix
itself. R25 speaks of the least model `M_{Cls,Δ}`, which the development does
not define (Theorem 5 is outside Stage 1-L); what is checked is that `⟦int::div⟧`
has no tuple `(1, 0, v)` and that the search drops the branch with `k = 0`,
so that the traversal of `p25(x)` is exhausted without an answer.

The fixture has a table of four built-ins: `member` with the definitions of
`Builtin.lean`, and `set::card`, `ord::lt`, `int::div`. `fixture_builtins_ok`
checks that this table satisfies (B1)–(B4), so the hypotheses of the proofs
are met by a table with a built-in of several completions, a polymorphic
functional one, a test and a partial one.
-/
import StreamLog.ConfigTyping
import StreamLog.DynBasic
import StreamLog.Regression
import StreamLog.Builtin

namespace StreamLog

/-! ### Fixture: a program with tables and derived predicates -/

namespace FxD

open Fx

/-! #### The built-ins of the fixture -/

/-- The canonical order `≺` of the fixture: numeric order on integer
literals; the fixture compares no other values. -/
def ltB : Term → Term → Bool
  | .const (.int m), .const (.int n) => decide (m < n)
  | _, _ => false

/-- `set::card : +set(⋄α) × −int` -/
def cardSchema : Schema := [(.inp, .set (nfParam 0)), (.out, .base .int)]
/-- `ord::lt : +⋄α × +⋄α` (a test) -/
def ltSchema : Schema := [(.inp, nfParam 0), (.inp, nfParam 0)]
/-- `int::div : +int × +int × −int` -/
def divSchema : Schema := [(.inp, .base .int), (.inp, .base .int), (.out, .base .int)]

/-- `⟦set::card⟧`: a set value and the number of its elements (a set value
of §1.3 lists each element once). -/
def cardInterp (tup : List Term) : Prop := ∃ vs : List Term, tup = [.setv vs, lit vs.length]
def cardCompletions : List Term → List (List Term)
  | [.setv vs] => [[lit vs.length]]
  | _ => []

/-- `⟦ord::lt⟧ = { (v, w) | v ≺ w }` -/
def ltInterp (tup : List Term) : Prop := ∃ v w, tup = [v, w] ∧ ltB v w = true
def ltCompletions : List Term → List (List Term)
  | [v, w] => if ltB v w then [[]] else []
  | _ => []

/-- `⟦int::div⟧ = { (x, y, ⌊x / y⌋) | y ≠ 0 }`, floored division. -/
def divInterp (tup : List Term) : Prop :=
  ∃ m n : Int, n ≠ 0 ∧ tup = [lit m, lit n, lit (m.fdiv n)]
def divCompletions : List Term → List (List Term)
  | [.const (.int m), .const (.int n)] => if n = 0 then [] else [[lit (m.fdiv n)]]
  | _ => []

def bsig (b : Sym) : Option Schema :=
  if b = "member" then some memberSchema
  else if b = "set::card" then some cardSchema
  else if b = "ord::lt" then some ltSchema
  else if b = "int::div" then some divSchema
  else none

def binterp (b : Sym) : List Term → Prop :=
  if b = "member" then memberInterp
  else if b = "set::card" then cardInterp
  else if b = "ord::lt" then ltInterp
  else if b = "int::div" then divInterp
  else fun _ => False

def bcompletions (b : Sym) : List Term → List (List Term) :=
  if b = "member" then memberCompletions
  else if b = "set::card" then cardCompletions
  else if b = "ord::lt" then ltCompletions
  else if b = "int::div" then divCompletions
  else fun _ => []

def Dd : Decls where
  dataParams := fun _ => none
  constOf := fun _ => none
  conSig := fun _ => none
  predSig := fun p =>
    if p = "one" then some [(.out, int)]
    else if p = "item" then some [(.out, int)]
    else if p = "p12" then some [(.inp, int)]
    else if p = "p13" then some [(.inp, int)]
    else if p = "pick" then some [(.inp, .set int), (.out, int)]
    else if p = "loop" then some [(.out, int)]
    else if p = "p21" then some [(.out, int)]
    else if p = "p25" then some [(.out, int)]
    else none
  procSig := fun _ => none
  gpuEligible := fun _ => False
  ext := NCtx.empty
  procClause := fun _ => none
  builtinSig := bsig

/-- The row clause `p(y) :- (y = n) . 0` of a one-column table. -/
def row (y : Var) (n : Int) : List Var × Goal := ([y], .unify (.var y) (lit n) .nil)

/-- * `table one`, `table item`: the single row `(1)`;
* `p12(n) :- (∃m:int) item(m) . 0`;
* `p13(n) :- (∃u:int) (u = 1) . (∃v:int) (v = 2) . 0`;
* `pick(s, x) :- member(x, s) . 0`;
* `loop(x) :- loop(x) . 0`;
* `p21(x) :- (x = 1) . 0` followed by `p21(y) :- p21(y) . 0`;
* `p25(x) :- int::div(1, 0, x) . 0`.

A variant is the clause with any choice of names. -/
def Pd : Program where
  D := Dd
  predVariants := fun p cs =>
    (p.sym = "one" ∧ ∃ y, cs = [row y 1]) ∨
    (p.sym = "item" ∧ ∃ y, cs = [row y 1]) ∨
    (p.sym = "p12" ∧ ∃ n m, cs = [([n], .ex m int (.call (.user (.plain "item")) [.var m] .nil))]) ∨
    (p.sym = "p13" ∧ ∃ n u v, cs = [([n], .ex u int (.unify (.var u) (lit 1)
        (.ex v int (.unify (.var v) (lit 2) .nil))))]) ∨
    (p.sym = "pick" ∧ ∃ s x, cs = [([s, x], .call .member [.var x, .var s] .nil)]) ∨
    (p.sym = "loop" ∧ ∃ x, cs = [([x], .call (.user (.plain "loop")) [.var x] .nil)]) ∨
    (p.sym = "p21" ∧ ∃ x y, cs = [([x], .unify (.var x) (lit 1) .nil),
        ([y], .call (.user (.plain "p21")) [.var y] .nil)]) ∨
    (p.sym = "p25" ∧ ∃ y, cs = [([y], .call (.builtin "int::div") [lit 1, lit 0, .var y] .nil)])
  procVariant := fun _ _ _ => False
  lt := fun v w => ltB v w = true
  bulkExt := fun _ _ => False
  interp := binterp
  completions := bcompletions

/-- the query variable -/
def x : Var := 0
/-- `[x ↦ 1]` -/
def η₁ : Subst := Subst.single x (lit 1)

theorem mgu₁ : IsMgu η₁ [.var x] [lit 1] := IsMgu.bind (by simp [lit, Term.vars])

/-! #### The table of the fixture satisfies (B1)–(B4) -/

theorem cardCompletions_mem {vin wout : List Term} :
    wout ∈ cardCompletions vin ↔ ∃ vs, vin = [.setv vs] ∧ wout = [lit vs.length] := by
  unfold cardCompletions
  split
  · rename_i vs
    constructor
    · intro h
      exact ⟨vs, rfl, List.mem_singleton.mp h⟩
    · rintro ⟨vs', e, rfl⟩
      cases e
      exact List.mem_singleton.mpr rfl
  · rename_i hne
    constructor
    · intro h
      cases h
    · rintro ⟨vs, rfl, _⟩
      exact absurd rfl (hne vs)

theorem ltCompletions_mem {vin wout : List Term} :
    wout ∈ ltCompletions vin ↔ ∃ v w, vin = [v, w] ∧ ltB v w = true ∧ wout = [] := by
  unfold ltCompletions
  split
  · rename_i v w
    constructor
    · intro hm
      by_cases h : ltB v w = true
      · rw [ite_eq_left h] at hm
        exact ⟨v, w, rfl, h, List.mem_singleton.mp hm⟩
      · rw [ite_eq_right h] at hm
        cases hm
    · rintro ⟨v', w', e, h, rfl⟩
      cases e
      rw [ite_eq_left h]
      exact List.mem_singleton.mpr rfl
  · rename_i hne
    constructor
    · intro h
      cases h
    · rintro ⟨v, w, rfl, _, _⟩
      exact absurd rfl (hne v w)

theorem divCompletions_mem {vin wout : List Term} :
    wout ∈ divCompletions vin ↔
      ∃ m n : Int, n ≠ 0 ∧ vin = [lit m, lit n] ∧ wout = [lit (m.fdiv n)] := by
  unfold divCompletions
  split
  · rename_i m n
    constructor
    · intro hm
      by_cases h : n = 0
      · rw [ite_eq_left h] at hm
        cases hm
      · rw [ite_eq_right h] at hm
        exact ⟨m, n, h, rfl, List.mem_singleton.mp hm⟩
    · rintro ⟨m', n', h, e, rfl⟩
      cases e
      rw [ite_eq_right h]
      exact List.mem_singleton.mpr rfl
  · rename_i hne
    constructor
    · intro h
      cases h
    · rintro ⟨m, n, _, rfl, _⟩
      exact absurd rfl (hne m n)

theorem card_ok {P : Program} {b : Sym} (hi : P.interp b = cardInterp)
    (hc : P.completions b = cardCompletions) : BuiltinOk P b cardSchema where
  nameFree := nameFree_of_plain (by decide)
  complete := by
    intro vin wout
    rw [hc, cardCompletions_mem]
    constructor
    · rintro ⟨vs, rfl, rfl⟩
      exact ⟨[.setv vs, lit vs.length], by rw [hi]; exact ⟨vs, rfl⟩, rfl, rfl, rfl⟩
    · rintro ⟨tup, ht, _, hin, hout⟩
      rw [hi] at ht
      obtain ⟨vs, rfl⟩ := ht
      exact ⟨vs, hin.symm, hout.symm⟩
  sorted := by
    intro vin _
    rw [hc]
    unfold cardCompletions
    split
    · exact List.pairwise_singleton _ _
    · exact List.Pairwise.nil
  typed := by
    intro sig hsig Δ vin wout _ hw
    obtain ⟨s, _, rfl⟩ := hsig
    rw [hc, cardCompletions_mem] at hw
    obtain ⟨vs, rfl, rfl⟩ := hw
    exact .cons (.const .int) .nil

theorem lt_ok {P : Program} {b : Sym} (hi : P.interp b = ltInterp)
    (hc : P.completions b = ltCompletions) : BuiltinOk P b ltSchema where
  nameFree := nameFree_of_plain (by decide)
  complete := by
    intro vin wout
    rw [hc, ltCompletions_mem]
    constructor
    · rintro ⟨v, w, rfl, h, rfl⟩
      exact ⟨[v, w], by rw [hi]; exact ⟨v, w, rfl, h⟩, rfl, rfl, rfl⟩
    · rintro ⟨tup, ht, _, hin, hout⟩
      rw [hi] at ht
      obtain ⟨v, w, rfl, h⟩ := ht
      exact ⟨v, w, hin.symm, h, hout.symm⟩
  sorted := by
    intro vin _
    rw [hc]
    unfold ltCompletions
    split
    · split
      · exact List.pairwise_singleton _ _
      · exact List.Pairwise.nil
    · exact List.Pairwise.nil
  typed := by
    intro sig hsig Δ vin wout _ hw
    obtain ⟨s, _, rfl⟩ := hsig
    rw [hc, ltCompletions_mem] at hw
    obtain ⟨v, w, rfl, _, rfl⟩ := hw
    exact .nil

theorem div_ok {P : Program} {b : Sym} (hi : P.interp b = divInterp)
    (hc : P.completions b = divCompletions) : BuiltinOk P b divSchema where
  nameFree := nameFree_of_plain (by decide)
  complete := by
    intro vin wout
    rw [hc, divCompletions_mem]
    constructor
    · rintro ⟨m, n, h, rfl, rfl⟩
      exact ⟨[lit m, lit n, lit (m.fdiv n)], by rw [hi]; exact ⟨m, n, h, rfl⟩, rfl, rfl, rfl⟩
    · rintro ⟨tup, ht, _, hin, hout⟩
      rw [hi] at ht
      obtain ⟨m, n, h, rfl⟩ := ht
      exact ⟨m, n, h, hin.symm, hout.symm⟩
  sorted := by
    intro vin _
    rw [hc]
    unfold divCompletions
    split
    · split
      · exact List.Pairwise.nil
      · exact List.pairwise_singleton _ _
    · exact List.Pairwise.nil
  typed := by
    intro sig hsig Δ vin wout _ hw
    obtain ⟨s, _, rfl⟩ := hsig
    rw [hc, divCompletions_mem] at hw
    obtain ⟨m, n, _, rfl, rfl⟩ := hw
    exact .cons (.const .int) .nil

/-- The table of the fixture satisfies (B1)–(B4): the hypothesis `BuiltinsOk`
of the proofs is met by `member` (several completions), `set::card`
(polymorphic, functional), `ord::lt` (a test) and `int::div` (partial). -/
theorem fixture_builtins_ok : BuiltinsOk Pd := by
  intro b sch hb
  have hb' : bsig b = some sch := hb
  have hi : Pd.interp b = binterp b := rfl
  have hc : Pd.completions b = bcompletions b := rfl
  unfold bsig at hb'
  unfold binterp at hi
  unfold bcompletions at hc
  by_cases h1 : b = "member"
  · rw [ite_eq_left h1] at hb' hi hc
    cases hb'
    exact member_ok hi hc
  · rw [ite_eq_right h1] at hb' hi hc
    by_cases h2 : b = "set::card"
    · rw [ite_eq_left h2] at hb' hi hc
      cases hb'
      exact card_ok hi hc
    · rw [ite_eq_right h2] at hb' hi hc
      by_cases h3 : b = "ord::lt"
      · rw [ite_eq_left h3] at hb' hi hc
        cases hb'
        exact lt_ok hi hc
      · rw [ite_eq_right h3] at hb' hi hc
        by_cases h4 : b = "int::div"
        · rw [ite_eq_left h4] at hb' hi hc
          cases hb'
          exact div_ok hi hc
        · rw [ite_eq_right h4] at hb'
          cases hb'

theorem bsig_member : Pd.D.builtinSig "member" = some memberSchema := by
  show bsig "member" = _
  unfold bsig
  rw [ite_eq_left rfl]

theorem bsig_card : Pd.D.builtinSig "set::card" = some cardSchema := by
  show bsig "set::card" = _
  unfold bsig
  rw [ite_eq_right (by decide), ite_eq_left rfl]

theorem bsig_lt : Pd.D.builtinSig "ord::lt" = some ltSchema := by
  show bsig "ord::lt" = _
  unfold bsig
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]

theorem bsig_div : Pd.D.builtinSig "int::div" = some divSchema := by
  show bsig "int::div" = _
  unfold bsig
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]

theorem interp_member : Pd.interp "member" = memberInterp := by
  show binterp "member" = _
  unfold binterp
  rw [ite_eq_left rfl]

theorem interp_div : Pd.interp "int::div" = divInterp := by
  show binterp "int::div" = _
  unfold binterp
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]

theorem comps_member : Pd.completions "member" = memberCompletions := by
  show bcompletions "member" = _
  unfold bcompletions
  rw [ite_eq_left rfl]

theorem comps_card : Pd.completions "set::card" = cardCompletions := by
  show bcompletions "set::card" = _
  unfold bcompletions
  rw [ite_eq_right (by decide), ite_eq_left rfl]

theorem comps_lt : Pd.completions "ord::lt" = ltCompletions := by
  show bcompletions "ord::lt" = _
  unfold bcompletions
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]

theorem comps_div : Pd.completions "int::div" = divCompletions := by
  show bcompletions "int::div" = _
  unfold bcompletions
  rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]

end FxD

open Fx FxD

/-! ### R7. Stores are finite

`M` defined on every channel name is not a store of a state: no `Δ` types
it. (With such an `M` there is no fresh name for R-NEWC.) -/
namespace R7

example : ¬ ∃ (Δ : NCtx) (Φ : FStore) (T : Tasks),
    WT Pd Δ ⟨Φ, fun _ => some ([], 1), T⟩ := by
  rintro ⟨Δ, Φ, T, Pis, h⟩
  obtain ⟨l, hl⟩ := h.finM
  obtain ⟨n, hn⟩ := exists_fresh l
  exact hn (hl n (Option.some_ne_none _))

end R7

/-! ### R8. The traversal of a query with one table row ends at `([], Y)`

`one(x)` for the table `one` with the row `(1)`. -/
namespace R8

def ū : List Term := [.var x]

/-- `D₀ ↦ ↦ ↦ ([], η)`: S-CALL, S-UNIFY, D-YIELD. The stack is empty and `Y`
lists the one success leaf. -/
example : Trav Pd (.user (.plain "one")) ū ([], [η₁]) := by
  have s1 : DStep Pd ū ([rootBranch (.user (.plain "one")) ū], [])
      ([(ū, .unify (.var x) (lit 1) .nil)], []) :=
    .step (SStep.call (cs := [row 1 1]) (Or.inl ⟨rfl, 1, rfl⟩) (by decide))
  have s2 : DStep Pd ū ([(ū, .unify (.var x) (lit 1) .nil)], []) ([([lit 1], .nil)], []) :=
    .step (SStep.unify mgu₁)
  have s3 : DStep Pd ū ([([lit 1], .nil)], []) ([], [] ++ [η₁]) := .yield mgu₁
  exact .tail (.tail (.tail .refl s1) s2) s3

/-- A configuration `([], Y)` has no step: the iterator is exhausted. -/
example (Y : List Subst) : ¬ ∃ c, DStep Pd ū ([], Y) c := by
  rintro ⟨c, h⟩
  cases h with
  | step h => cases h

end R8

/-! ### R12. The path witness for a local variable

`p12(n) :- (∃m:int) item(m) . 0`, query `p12(0)`. The query tuple is `tup(0)`
at every node; the history is `(1)` at the leaf. -/
namespace R12

def b0 : HBranch := ([lit 0], [], .call (.user (.plain "p12")) [lit 0] .nil)
def b1 : HBranch := ([lit 0], [], .ex 11 int (.call (.user (.plain "item")) [.var 11] .nil))
def b2 : HBranch := ([lit 0], [(.var 0, int)], .call (.user (.plain "item")) [.var 0] .nil)
def b3 : HBranch := ([lit 0], [(.var 0, int)], .unify (.var 0) (lit 1) .nil)
def b4 : HBranch := ([lit 0], [(lit 1, int)], .nil)

example : Star (HChild Pd) b0 b4 := by
  have s1 : HChild Pd b0 b1 :=
    HChild.call (cs := [([10], .ex 11 int (.call (.user (.plain "item")) [.var 11] .nil))])
      (Or.inr (Or.inr (Or.inl ⟨rfl, 10, 11, rfl⟩))) (by decide) (.head _)
  have s2 : HChild Pd b1 b2 :=
    HChild.ex (x' := 0) (by decide) (by decide) (by decide) (by decide)
  have s3 : HChild Pd b2 b3 :=
    HChild.call (cs := [row 1 1]) (Or.inr (Or.inl ⟨rfl, 1, rfl⟩)) (by decide) (.head _)
  have s4 : HChild Pd b3 b4 := HChild.unify mgu₁
  exact .tail (.tail (.tail (.tail .refl s1) s2) s3) s4

/-- The first component alone says nothing about the witness for `m`: it is
the same at the root and at the leaf. -/
example : b0.1 = b4.1 := rfl

end R12

/-! ### R13. The path grounding is indexed by introductions, not by names

`p13(n) :- (∃u:int) (u = 1) . (∃v:int) (v = 2) . 0`, query `p13(0)`; both
S-EXISTS steps choose the name `0`. -/
namespace R13

def body : Goal :=
  .ex 11 int (.unify (.var 11) (lit 1) (.ex 12 int (.unify (.var 12) (lit 2) .nil)))
def b0 : HBranch := ([lit 0], [], .call (.user (.plain "p13")) [lit 0] .nil)
def b1 : HBranch := ([lit 0], [], body)
def b2 : HBranch := ([lit 0], [(.var 0, int)],
  .unify (.var 0) (lit 1) (.ex 12 int (.unify (.var 12) (lit 2) .nil)))
def b3 : HBranch := ([lit 0], [(lit 1, int)], .ex 12 int (.unify (.var 12) (lit 2) .nil))
def b4 : HBranch := ([lit 0], [(lit 1, int), (.var 0, int)], .unify (.var 0) (lit 2) .nil)
def b5 : HBranch := ([lit 0], [(lit 1, int), (lit 2, int)], .nil)

theorem mgu₂ : IsMgu (Subst.single 0 (lit 2)) [.var 0] [lit 2] :=
  IsMgu.bind (by simp [lit, Term.vars])

/-- The second choice of the name `0` is legal: after the first unifier it
occurs nowhere. The final history is `(1, 2)`. -/
example : Star (HChild Pd) b0 b5 := by
  have s1 : HChild Pd b0 b1 :=
    HChild.call (cs := [([10], body)])
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, 10, 11, 12, rfl⟩)))) (by decide) (.head _)
  have s2 : HChild Pd b1 b2 :=
    HChild.ex (x' := 0) (by decide) (by decide) (by decide) (by decide)
  have s3 : HChild Pd b2 b3 := HChild.unify mgu₁
  have s4 : HChild Pd b3 b4 :=
    HChild.ex (x' := 0) (by decide) (by decide) (by decide) (by decide)
  have s5 : HChild Pd b4 b5 := HChild.unify mgu₂
  exact .tail (.tail (.tail (.tail (.tail .refl s1) s2) s3) s4) s5

/-- Wrong: a grounding keyed by variable names would have to map `0` to both
`1` and `2`. -/
example : ¬ ∃ σ : Subst, σ.app 0 = lit 1 ∧ σ.app 0 = lit 2 := by
  rintro ⟨σ, h1, h2⟩
  rw [h1] at h2
  simp [lit] at h2

end R13

/-! ### R15. `↓` is not defined under an unexecuted binder

`p(n) :- (∃m:int) (m = 1) . 0`, S-EXISTS renaming `m` to `z`: the witness for
the binder is the history entry of its S-EXISTS step (R12, R13). -/
namespace R15

def m : Var := 11
def z : Var := 0

/-- Wrong: applying the later unifier `[z ↦ 1]` to the bound occurrence
spelled `m` does not give `1`. -/
example : (Term.var m).subst (Subst.single z (lit 1)) = .var m := rfl

/-- Correct: applied to the variable the step introduced, it does. -/
example : (Term.var z).subst (Subst.single z (lit 1)) = lit 1 := rfl

end R15

/-! ### R16. The ownership equation fixes the payload type

`Δ(φ) = fut(int)`, `Φ(φ) = None`, and a task `(φ! := "a") . 0`, which can
only be typed with `φ! : prom(string)`. -/
namespace R16

def φ : Name := 5
def Δ : NCtx := NCtx.empty.ext φ (.fut int)
def S : State :=
  ⟨setAt (fun _ => none) φ (some .unbound), fun _ => none,
    setAt (fun _ => none) 0 (some ⟨.act (.bind (.fut φ) (slit "a")) .nil, .run⟩)⟩

example : ¬ WT Pd Δ S := by
  rintro ⟨Pis, h⟩
  obtain ⟨Γ, _, hty⟩ := (h.tasks 0 ⟨.act (.bind (.fut φ) (slit "a")) .nil, .run⟩ rfl).proc
  have hty' : Typed Dd VSet.empty Γ Δ (Pis 0) (.act (.bind (.fut φ) (slit "a")) .nil) := hty
  cases hty' with
  | bind hw ht _ _ =>
    obtain ⟨φ', e, _, hΔ⟩ := (h.own (.fut φ) _).mp ⟨0, hw⟩
    cases e
    cases const_ty ht
    have e2 : Δ φ = some (.fut int) := rfl
    rw [e2] at hΔ
    cases hΔ

end R16

/-! ### R19 and §4.1. A status must be a prefix of the traversal

`loop(x) :- loop(x) . 0`: the traversal of `loop(x)` is infinite and never has
an empty stack. -/
namespace R19

def ū : List Term := [.var x]

/-- Every configuration of the traversal of `loop(x)` is the root one. -/
theorem trav_loop {c : IterCfg} (h : Trav Pd (.user (.plain "loop")) ū c) :
    c = ([rootBranch (.user (.plain "loop")) ū], []) := by
  unfold Trav at h
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    subst ih
    cases hstep with
    | step hs =>
      cases hs with
      | call hv _ =>
        simp [Pd, Ref.plain] at hv
        obtain ⟨y, rfl⟩ := hv
        simp [rootBranch, ū, Subst.zip, Subst.upd, Subst.app, Goal.thread, Goal.subst,
          Term.substL, Term.subst, Ref.plain]

/-- The candidate status `⟨once loop(x) . P, srch([], ∅)⟩` is excluded,
although it has no stack entry and no success leaf unaccounted for. -/
example (Q : Proc) : ¬ SearchInv Pd (.act (.once (.user (.plain "loop")) ū) Q) [] [] := by
  rintro ⟨p, ū', ot, Y, hq, ht, _⟩
  cases hq
  have e := trav_loop ht
  cases e

end R19

/-! ### R20. A built-in is never the subject of an S-CALL step

`pick(s, x) :- member(x, s) . 0`, query `pick({1}, x)`. -/
namespace R20

def ū : List Term := [.setv [lit 1], .var x]

/-- S-CALL on `pick`, then S-BUILTIN, then the S-UNIFY of the chosen element. -/
example : SStep Pd [(ū, .call (.user (.plain "pick")) ū .nil)]
    [(ū, .call .member [.var x, .setv [lit 1]] .nil)] :=
  SStep.call (cs := [([10, 11], .call .member [.var 11, .var 10] .nil)])
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, 10, 11, rfl⟩))))) (by decide)

/-- S-BUILTIN for `member(x, {1})`: the input is the set, the completions are
the one-tuple `(1)`, and the branch receives the equation `x = 1`. -/
example : SStep Pd [(ū, .call .member [.var x, .setv [lit 1]] .nil)]
    [(ū, .unify (.var x) (lit 1) .nil)] := by
  have h := SStep.builtin (P := Pd) (r := ū) (ū := [.var x, .setv [lit 1]]) (G := .nil)
    (Ξ := []) bsig_member rfl
  rw [comps_member] at h
  exact h

example : SStep Pd [(ū, .unify (.var x) (lit 1) .nil)]
    [([.setv [lit 1], lit 1], .nil)] :=
  SStep.unify mgu₁

/-- The only S-rule for a call of `member` at the head is S-BUILTIN: there is
no S-CALL step for a built-in. -/
example (r args : List Term) (G : Goal) (Ξ Ξ' : Stack)
    (h : SStep Pd ((r, .call .member args G) :: Ξ) Ξ') :
    ∃ sch, Pd.D.builtinSig "member" = some sch ∧
      Ξ' = (Pd.completions "member" (pick .inp sch.modes args)).map
        (fun wout => (r, Goal.eqs (pick .out sch.modes args) wout G)) ++ Ξ := by
  cases h with
  | builtin hsch _ => exact ⟨_, hsch, rfl⟩

/-- The condition of the call in the ground clause instance
`pick({1}, 1) :- member(1, {1})` is membership in `⟦member⟧`. -/
example : Pd.interp "member" [lit 1, .setv [lit 1]] := by
  rw [interp_member]
  exact ⟨lit 1, [lit 1], rfl, List.mem_singleton.mpr rfl⟩

end R20

/-! ### R21. A searching state need not have a unique witness

`p21(x) :- (x = 1) . 0` followed by `p21(y) :- p21(y) . 0`. After each yield
the traversal is back at the root stack with one more copy of the answer. -/
namespace R21

def ū : List Term := [.var x]
def R : Stack := [rootBranch (.user (.plain "p21")) ū]

/-- S-CALL, S-UNIFY, D-YIELD lead from the root stack back to the root stack. -/
theorem round (Y : List Subst) : Star (DStep Pd ū) (R, Y) (R, Y ++ [η₁]) := by
  have s1 : DStep Pd ū (R, Y)
      ([(ū, .unify (.var x) (lit 1) .nil), (ū, .call (.user (.plain "p21")) [.var x] .nil)], Y) :=
    .step (SStep.call
      (cs := [([1], .unify (.var 1) (lit 1) .nil), ([2], .call (.user (.plain "p21")) [.var 2] .nil)])
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, 1, 2, rfl⟩))))))) (by decide))
  have s2 : DStep Pd ū
      ([(ū, .unify (.var x) (lit 1) .nil), (ū, .call (.user (.plain "p21")) [.var x] .nil)], Y)
      ([([lit 1], .nil), (ū, .call (.user (.plain "p21")) [.var x] .nil)], Y) :=
    .step (SStep.unify mgu₁)
  have s3 : DStep Pd ū ([([lit 1], .nil), (ū, .call (.user (.plain "p21")) [.var x] .nil)], Y)
      (R, Y ++ [η₁]) := .yield mgu₁
  exact .tail (.tail (.tail .refl s1) s2) s3

theorem trav1 : Trav Pd (.user (.plain "p21")) ū (R, [η₁]) := round []
theorem trav2 : Trav Pd (.user (.plain "p21")) ū (R, [η₁, η₁]) := Star.trans (round []) (round [η₁])

/-- The status `srch(R, {1})` of `d = all(x : p21(x))` is justified by the
configuration after one yield … -/
example (d : Term) (Q : Proc) :
    SearchInv Pd (.act (.all .dfs d (.var x) (.user (.plain "p21")) ū) Q) R [lit 1] := by
  refine ⟨_, _, _, [η₁], .all, trav1, fun v => ⟨fun hv => ?_, ?_⟩⟩
  · rw [List.mem_singleton.mp hv]
    exact ⟨η₁, .head _, rfl⟩
  · rintro ⟨η', hη', e⟩
    rw [List.mem_singleton.mp hη'] at e
    rw [e]
    exact .head _

/-- … and by the configuration after two, whose `Y` has two copies of the
answer. -/
example (d : Term) (Q : Proc) :
    SearchInv Pd (.act (.all .dfs d (.var x) (.user (.plain "p21")) ū) Q) R [lit 1] := by
  refine ⟨_, _, _, [η₁, η₁], .all, trav2, fun v => ⟨fun hv => ?_, ?_⟩⟩
  · rw [List.mem_singleton.mp hv]
    exact ⟨η₁, .head _, rfl⟩
  · rintro ⟨η', hη', e⟩
    have hη : η' = η₁ := by
      rcases List.mem_cons.mp hη' with h | h
      · exact h
      · exact List.mem_singleton.mp h
    rw [hη] at e
    rw [e]
    exact .head _

/-- So the witness of a searching state is not unique: two traversal
prefixes of different length reach the same stack. -/
example : ∃ Y₁ Y₂ : List Subst, Y₁.length ≠ Y₂.length ∧
    Trav Pd (.user (.plain "p21")) ū (R, Y₁) ∧ Trav Pd (.user (.plain "p21")) ū (R, Y₂) :=
  ⟨[η₁], [η₁, η₁], by decide, trav1, trav2⟩

end R21

/-! ### R23. One interpretation for all instances

v0.10 states R23 for the calls `set::card(({} : set(int)), n)` and
`set::card(({} : set(string)), n)`, and for `set::card({}, n)` without an
ascription. Ascriptions are removed before §3 and §4 (§1.3), so all three are
the one call `set::card({}, n)` here, typed at the instance
`+set(int) × −int` and at `+set(string) × −int`. What is checked: both
instances type the call ((query)), the completion `(0)` is typed at the `−`
position of both ((B4)), and S-BUILTIN gives the call exactly one successor,
which no instance enters. That the call without an ascription has an open
instance is checked by the two different signatures that type it; its
rejection by §2.7 is a requirement on the checker, which the development does
not model (§2.7 is not part of §3 and §4). -/
namespace R23

def n : Var := 0
def args : List Term := [.setv [], .var n]
def Γ : Ctx := Ctx.empty.ext n int .u

/-- (query) admits an instance of the schema: every name-free `τ` gives an
instance `+set(τ) × −int` that types the call. -/
theorem typed_at (τ : Ty) (hτ : τ.NameFree Dd) :
    Query Dd NCtx.empty Γ (.builtin "set::card") args (Γ.mark [n]) :=
  ⟨[(.inp, .set τ), (.out, int)],
    ⟨cardSchema, bsig_card, inst0 τ, inst0_ok hτ, by simp [cardSchema, Schema.inst, inst0]; rfl⟩,
    .cons (.set (fun v hv => by cases hv) hτ)
      (fun _ x hx => by simp [Term.vars, Term.varsL] at hx)
      (.cons (.var (m := .u) rfl) (fun h => by cases h) .nil), rfl⟩

/-- Both instances type the call … -/
example : Query Dd NCtx.empty Γ (.builtin "set::card") args (Γ.mark [n]) :=
  typed_at int (Ty.NameFree.base _ _)

example : Query Dd NCtx.empty Γ (.builtin "set::card") args (Γ.mark [n]) :=
  typed_at str (Ty.NameFree.base _ _)

/-- … and they are different signatures: the call does not show which one
the type checker picks. -/
example :
    ([(.inp, .set int), (.out, int)] : List (IO × Ty)) ≠ [(.inp, .set str), (.out, int)] := by
  decide

/-- (B4): the completion `(0)` is typed at the `−` position of every instance. -/
example (τ : Ty) (hτ : τ.NameFree Dd) : TyL Dd NCtx.empty Ctx.empty [lit 0] [int] :=
  (fixture_builtins_ok "set::card" cardSchema bsig_card).typed [(.inp, .set τ), (.out, int)]
    ⟨inst0 τ, inst0_ok hτ, by simp [cardSchema, Schema.inst, inst0]; rfl⟩ NCtx.empty
    [.setv []] [lit 0] (.cons (.set (fun v hv => by cases hv) hτ) .nil)
    (by rw [comps_card]; exact List.mem_singleton.mpr rfl)

/-- S-BUILTIN consults no instance: the call has exactly one successor, with
the completion `(0)`, whichever instance typed it. An interpretation indexed by
instances could not be stated with this rule. -/
example (r : List Term) (G : Goal) (Ξ' : Stack)
    (h : SStep Pd [(r, .call (.builtin "set::card") args G)] Ξ') :
    Ξ' = [(r, .unify (.var n) (lit 0) G)] := by
  cases h with
  | builtin hsch _ =>
    rw [bsig_card] at hsch
    cases hsch
    rw [comps_card]
    rfl

end R23

/-! ### R24. A test binds nothing, and a failed test has no child

The branches `⟨r, ord::lt(1, 2) . G⟩` and `⟨r, ord::lt(2, 1) . G⟩`. -/
namespace R24

theorem lt12 : ltB (lit 1) (lit 2) = true := by decide
theorem lt21 : ltB (lit 2) (lit 1) = false := by decide

theorem comps12 : Pd.completions "ord::lt" (pick .inp ltSchema.modes [lit 1, lit 2]) = [[]] := by
  rw [comps_lt]
  show (if ltB (lit 1) (lit 2) = true then [[]] else []) = [[]]
  rw [lt12]
  rfl

theorem comps21 : Pd.completions "ord::lt" (pick .inp ltSchema.modes [lit 2, lit 1]) = [] := by
  rw [comps_lt]
  show (if ltB (lit 2) (lit 1) = true then [[]] else []) = []
  rw [lt21]
  rfl

/-- `ord::lt(1, 2)`: the single child is `⟨r, G⟩`, with no equation; its goal is
the goal `G` as it was. -/
example (r : List Term) (G : Goal) (Ξ : Stack) :
    SStep Pd ((r, .call (.builtin "ord::lt") [lit 1, lit 2] G) :: Ξ) ((r, G) :: Ξ) := by
  have h := SStep.builtin (P := Pd) (r := r) (ū := [lit 1, lit 2]) (G := G) (Ξ := Ξ) bsig_lt rfl
  rw [comps12] at h
  exact h

/-- `ord::lt(2, 1)`: the branch is dropped, S-BUILTIN with `k = 0`. -/
example (r : List Term) (G : Goal) (Ξ : Stack) :
    SStep Pd ((r, .call (.builtin "ord::lt") [lit 2, lit 1] G) :: Ξ) Ξ := by
  have h := SStep.builtin (P := Pd) (r := r) (ū := [lit 2, lit 1]) (G := G) (Ξ := Ξ) bsig_lt rfl
  rw [comps21] at h
  exact h

/-- Wrong: a test that must bind something, or a second child. The successor
of `⟨r, ord::lt(1, 2) . G⟩` is exactly `⟨r, G⟩`. -/
example (r : List Term) (G : Goal) (Ξ Ξ' : Stack)
    (h : SStep Pd ((r, .call (.builtin "ord::lt") [lit 1, lit 2] G) :: Ξ) Ξ') :
    Ξ' = (r, G) :: Ξ := by
  cases h with
  | builtin hsch _ =>
    rw [bsig_lt] at hsch
    cases hsch
    rw [comps12]
    rfl

/-- Wrong: a child for a failed test. `⟨r, ord::lt(2, 1) . G⟩` is a failure
leaf: it has no child in the search tree. -/
example (r : List Term) (G : Goal) :
    ¬ ∃ i b', Child Pd (r, .call (.builtin "ord::lt") [lit 2, lit 1] G) i b' := by
  rintro ⟨i, b', Ξ', h, hi⟩
  cases h with
  | builtin hsch _ =>
    rw [bsig_lt] at hsch
    cases hsch
    rw [comps21] at hi
    simp at hi

end R24

/-! ### R25. A partial built-in fails its branch; there is no error

`pred p25 : −int`, `p25(x) :- int::div(1, 0, x) . 0`. -/
namespace R25

def ū : List Term := [.var x]
/-- the branch after S-CALL -/
def mid : Branch := (ū, .call (.builtin "int::div") [lit 1, lit 0, .var x] .nil)

/-- No tuple `(1, 0, v)` is in `⟦int::div⟧`. -/
example (v : Term) : ¬ Pd.interp "int::div" [lit 1, lit 0, v] := by
  rw [interp_div]
  rintro ⟨m, k, hk, e⟩
  simp [lit] at e
  exact hk e.2.1.symm

/-- So `int::div(1, 0, ·)` has no completion. -/
example : Pd.completions "int::div" [lit 1, lit 0] = [] := by
  rw [comps_div]
  rfl

/-- S-CALL, then S-BUILTIN with `k = 0`: the traversal of `p25(x)` is
exhausted, without an answer and without an error. -/
example : Trav Pd (.user (.plain "p25")) ū ([], []) := by
  have s1 : DStep Pd ū ([rootBranch (.user (.plain "p25")) ū], []) ([mid], []) :=
    .step (SStep.call (cs := [([1], .call (.builtin "int::div") [lit 1, lit 0, .var 1] .nil)])
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, 1, rfl⟩)))))))
      (by decide))
  have s2 : DStep Pd ū ([mid], []) ([], []) := by
    have h := SStep.builtin (P := Pd) (r := ū) (ū := [lit 1, lit 0, .var x]) (G := .nil)
      (Ξ := []) bsig_div rfl
    rw [comps_div] at h
    exact .step h
  exact .tail (.tail .refl s1) s2

/-- Wrong: a default value or an error. Every configuration of the traversal
is one of these three, and none has yielded an answer: no `p25(v)` is
computed, as no `p25(v)` holds. -/
theorem trav_p25 {c : IterCfg} (h : Trav Pd (.user (.plain "p25")) ū c) :
    c = ([rootBranch (.user (.plain "p25")) ū], []) ∨ c = ([mid], []) ∨ c = ([], []) := by
  unfold Trav at h
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hstep ih =>
    rcases ih with rfl | rfl | rfl
    · cases hstep with
      | step hs =>
        cases hs with
        | call hv _ =>
          simp [Pd, Ref.plain] at hv
          obtain ⟨y, rfl⟩ := hv
          refine Or.inr (Or.inl ?_)
          simp [mid, ū, lit, Subst.zip, Subst.upd, Subst.app, Goal.thread, Goal.subst,
            Term.substL, Term.subst]
    · cases hstep with
      | step hs =>
        cases hs with
        | builtin hsch _ =>
          rw [bsig_div] at hsch
          cases hsch
          refine Or.inr (Or.inr ?_)
          rw [comps_div]
          rfl
    · cases hstep with
      | step hs => cases hs

example {c : IterCfg} (h : Trav Pd (.user (.plain "p25")) ū c) : c.2 = [] := by
  rcases trav_p25 h with rfl | rfl | rfl <;> rfl

end R25

end StreamLog
