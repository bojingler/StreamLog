/-
StreamLog v0.8, §4.5: the regression cases that concern the dynamic layer, as
tests of the definitions of `Dynamic.lean` and `ConfigTyping.lean`. They come
before every proof about search and steps in the import order.

Encoded here: R7, R8, R12, R13, R15, R16, R19 (through the `loop` example of
§4.1), R20, R21. R19 itself is a statement about decidability and is not a
statement of this object language; what is checked is the fact it rests on: a
status with an empty stack is not a prefix of a traversal that never empties
its stack, and the witness of a status is the traversal prefix itself.
-/
import StreamLog.ConfigTyping
import StreamLog.DynBasic
import StreamLog.Regression

namespace StreamLog

/-! ### Fixture: a program with tables and derived predicates -/

namespace FxD

open Fx

def Dd : Decls where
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
    else none
  procSig := fun _ => none
  gpuEligible := fun _ => False
  ext := NCtx.empty
  procClause := fun _ => none

/-- The row clause `p(y) :- (y = n) . 0` of a one-column table. -/
def row (y : Var) (n : Int) : List Var × Goal := ([y], .unify (.var y) (lit n) .nil)

/-- * `table one`, `table item`: the single row `(1)`;
* `p12(n) :- (∃m:int) item(m) . 0`;
* `p13(n) :- (∃u:int) (u = 1) . (∃v:int) (v = 2) . 0`;
* `pick(s, x) :- member(x, s) . 0`;
* `loop(x) :- loop(x) . 0`;
* `p21(x) :- (x = 1) . 0` followed by `p21(y) :- p21(y) . 0`.

A variant is the clause with any choice of names. -/
def Pd : Program where
  D := Dd
  predVariants := fun p cs =>
    (p = "one" ∧ ∃ y, cs = [row y 1]) ∨
    (p = "item" ∧ ∃ y, cs = [row y 1]) ∨
    (p = "p12" ∧ ∃ n m, cs = [([n], .ex m int (.call (.user "item") [.var m] .nil))]) ∨
    (p = "p13" ∧ ∃ n u v, cs = [([n], .ex u int (.unify (.var u) (lit 1)
        (.ex v int (.unify (.var v) (lit 2) .nil))))]) ∨
    (p = "pick" ∧ ∃ s x, cs = [([s, x], .call .member [.var x, .var s] .nil)]) ∨
    (p = "loop" ∧ ∃ x, cs = [([x], .call (.user "loop") [.var x] .nil)]) ∨
    (p = "p21" ∧ ∃ x y, cs = [([x], .unify (.var x) (lit 1) .nil),
        ([y], .call (.user "p21") [.var y] .nil)])
  procVariant := fun _ _ _ => False
  canonical := fun _ => True
  bulkExt := fun _ _ => False

/-- the query variable -/
def x : Var := 0
/-- `[x ↦ 1]` -/
def η₁ : Subst := Subst.single x (lit 1)

theorem mgu₁ : IsMgu η₁ [.var x] [lit 1] := IsMgu.bind (by simp [lit, Term.vars])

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
example : Trav Pd (.user "one") ū ([], [η₁]) := by
  have s1 : DStep Pd ū ([rootBranch (.user "one") ū], [])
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

def b0 : HBranch := ([lit 0], [], .call (.user "p12") [lit 0] .nil)
def b1 : HBranch := ([lit 0], [], .ex 11 int (.call (.user "item") [.var 11] .nil))
def b2 : HBranch := ([lit 0], [(.var 0, int)], .call (.user "item") [.var 0] .nil)
def b3 : HBranch := ([lit 0], [(.var 0, int)], .unify (.var 0) (lit 1) .nil)
def b4 : HBranch := ([lit 0], [(lit 1, int)], .nil)

example : Star (HChild Pd) b0 b4 := by
  have s1 : HChild Pd b0 b1 :=
    HChild.call (cs := [([10], .ex 11 int (.call (.user "item") [.var 11] .nil))])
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
def b0 : HBranch := ([lit 0], [], .call (.user "p13") [lit 0] .nil)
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
    have hτ : some (Ty.base .string) = some _ := const_ty ht
    cases hτ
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
theorem trav_loop {c : IterCfg} (h : Trav Pd (.user "loop") ū c) :
    c = ([rootBranch (.user "loop") ū], []) := by
  unfold Trav at h
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    subst ih
    cases hstep with
    | step hs =>
      cases hs with
      | call hv _ =>
        simp [Pd] at hv
        obtain ⟨y, rfl⟩ := hv
        simp [rootBranch, ū, Subst.zip, Subst.upd, Subst.app, Goal.thread, Goal.subst,
          Term.substL, Term.subst]

/-- The candidate status `⟨once loop(x) . P, srch([], ∅)⟩` is excluded,
although it has no stack entry and no success leaf unaccounted for. -/
example (Q : Proc) : ¬ SearchInv Pd (.act (.once (.user "loop") ū) Q) [] [] := by
  rintro ⟨p, ū', ot, Y, hq, ht, _⟩
  cases hq
  have e := trav_loop ht
  cases e

end R19

/-! ### R20. `member` is never the subject of an S-CALL step

`pick(s, x) :- member(x, s) . 0`, query `pick({1}, x)`. -/
namespace R20

def ū : List Term := [.setv [lit 1], .var x]

/-- S-CALL on `pick`, then S-MEMBER, then the S-UNIFY of the chosen element. -/
example : SStep Pd [(ū, .call (.user "pick") ū .nil)]
    [(ū, .call .member [.var x, .setv [lit 1]] .nil)] :=
  SStep.call (cs := [([10, 11], .call .member [.var 11, .var 10] .nil)])
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, 10, 11, rfl⟩))))) (by decide)

example : SStep Pd [(ū, .call .member [.var x, .setv [lit 1]] .nil)]
    [(ū, .unify (.var x) (lit 1) .nil)] :=
  SStep.member

example : SStep Pd [(ū, .unify (.var x) (lit 1) .nil)]
    [([.setv [lit 1], lit 1], .nil)] :=
  SStep.unify mgu₁

/-- The only S-rule for a `member` call at the head is S-MEMBER. -/
example (r args : List Term) (G : Goal) (Ξ Ξ' : Stack)
    (h : SStep Pd ((r, .call .member args G) :: Ξ) Ξ') :
    ∃ u vs, args = [u, .setv vs] ∧ Ξ' = vs.map (fun v => (r, Goal.unify u v G)) ++ Ξ := by
  cases h with
  | member => exact ⟨_, _, rfl, rfl⟩

end R20

/-! ### R21. A searching state need not have a unique witness

`p21(x) :- (x = 1) . 0` followed by `p21(y) :- p21(y) . 0`. After each yield
the traversal is back at the root stack with one more copy of the answer. -/
namespace R21

def ū : List Term := [.var x]
def R : Stack := [rootBranch (.user "p21") ū]

/-- S-CALL, S-UNIFY, D-YIELD lead from the root stack back to the root stack. -/
theorem round (Y : List Subst) : Star (DStep Pd ū) (R, Y) (R, Y ++ [η₁]) := by
  have s1 : DStep Pd ū (R, Y)
      ([(ū, .unify (.var x) (lit 1) .nil), (ū, .call (.user "p21") [.var x] .nil)], Y) :=
    .step (SStep.call
      (cs := [([1], .unify (.var 1) (lit 1) .nil), ([2], .call (.user "p21") [.var 2] .nil)])
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, 1, 2, rfl⟩)))))) (by decide))
  have s2 : DStep Pd ū
      ([(ū, .unify (.var x) (lit 1) .nil), (ū, .call (.user "p21") [.var x] .nil)], Y)
      ([([lit 1], .nil), (ū, .call (.user "p21") [.var x] .nil)], Y) :=
    .step (SStep.unify mgu₁)
  have s3 : DStep Pd ū ([([lit 1], .nil), (ū, .call (.user "p21") [.var x] .nil)], Y)
      (R, Y ++ [η₁]) := .yield mgu₁
  exact .tail (.tail (.tail .refl s1) s2) s3

theorem trav1 : Trav Pd (.user "p21") ū (R, [η₁]) := round []
theorem trav2 : Trav Pd (.user "p21") ū (R, [η₁, η₁]) := Star.trans (round []) (round [η₁])

/-- The status `srch(R, {1})` of `d = all(x : p21(x))` is justified by the
configuration after one yield … -/
example (d : Term) (Q : Proc) :
    SearchInv Pd (.act (.all .dfs d (.var x) (.user "p21") ū) Q) R [lit 1] := by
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
    SearchInv Pd (.act (.all .dfs d (.var x) (.user "p21") ū) Q) R [lit 1] := by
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
    Trav Pd (.user "p21") ū (R, Y₁) ∧ Trav Pd (.user "p21") ū (R, Y₂) :=
  ⟨[η₁], [η₁, η₁], by decide, trav1, trav2⟩

end R21

end StreamLog
