/-
# Regression cases of specification v0.12 (§4.5)

The goals of v0.12: a negated call `¬p(ū)` and an aggregate `(d = k{z̄:τ̄ | p(ū)})`
(§1.4), and the search rules S-NOT and S-AGG (§3.4). The rules read the outcome of the
traversal of the level below from the program (`Program.negates`, `Program.collects`), as
S-BUILTIN reads the completions of a built-in; R31 and R33 check what a rule does with the
outcome "infinite": the stack steps to itself, so the search neither stops nor answers.
R32 and R34 are about the model and Theorem 5, and come with them.
-/
import StreamLog.Regression
import StreamLog.RegressionDyn

namespace StreamLog

namespace V12

open Fx

/-- `p` of the cases below. -/
def pq : PredSym := .user (.plain "q")

/-- `(d = count{x:int | q(x, y)})`, the destination `d` variable 0, the tuple variable
`x` variable 1, the group variable `y` variable 2. -/
def countQ : Goal := .agg .count (.var 0) [(1, int)] pq [.var 1, .var 2] .nil

/-- A substitution does not reach the tuple variables of an aggregate: they are binders
(§1.4; v0.12 departs from its proposal here, item 9(b)). The destination and the group
variables are substituted. -/
example :
    countQ.subst (fun y => if y = 1 then some (lit 7) else if y = 0 ∨ y = 2 then some (lit 3)
      else none) =
      .agg .count (lit 3) [(1, int)] pq [.var 1, lit 3] .nil := by
  simp [countQ, Goal.subst, Term.subst, Term.substL, Subst.eraseL, Subst.erase, Subst.app]

/-- The binders of the aggregate are its tuple variables. -/
example : countQ.bv = [1] := rfl

/-- Its variables are the destination's, the tuple's, and the atom's. -/
example : countQ.vars = [0, 1, 1, 2] := rfl

/-- A negated call binds nothing and substitutes its arguments. -/
example : (Goal.neg pq [.var 2] .nil).subst (fun y => if y = 2 then some (lit 3) else none) =
    .neg pq [lit 3] .nil := by
  simp [Goal.subst, Term.subst, Term.substL, Subst.app]

/-- Neither goal is a goal of v0.11: the results proved for v0.11 do not speak of them. -/
example : ¬ countQ.Positive := id
example : ¬ (Goal.neg pq [.var 2] .nil).Positive := id
example : (Goal.call pq [.var 2] .nil).Positive := trivial

end V12

open Fx FxD

/-! ### R31. A negated call whose traversal does not end

`pred nl : +int` with `nl(x) :- ¬lead(x) . 0`, `lead` of §5.3, and the task
`⟨once nl(0) . P, srch([⟨tup(0), ¬lead(0) . 0⟩], ∅)⟩`. `𝒯(lead(0))` is infinite and has no
success leaf. With "no step" for this case the task would have no transition (Theorem 2
fails); S-NOT puts the same stack back, so the task searches forever. -/

namespace R31

def lead : PredSym := .user (.plain "lead")

/-- The fixture of the dynamic cases, with the outcome of the level below: the traversal
of `lead(0)` is infinite. -/
def Pn : Program :=
  { Pd with
    negates := fun q _ => match q with
      | .user r => if r.sym = "lead" then .infinite else .exhausted
      | .builtin _ => .exhausted }

/-- The branch at the negated call. -/
def b : Branch := ([lit 0], .neg lead [lit 0] .nil)

/-- The search has a step: the stack steps to itself. -/
example : SStep Pn [b] [b] := .notDiv rfl rfl

/-- And no other: neither S-NOT's first case (the branch dropped) nor its second (the
branch going on to its success leaf). -/
theorem only_itself {Ξ : Stack} (h : SStep Pn [b] Ξ) : Ξ = [b] := by
  cases h with
  | notYes _ h₂ => cases h₂
  | notNo _ h₂ => cases h₂
  | notDiv => rfl

/-- So every stack the search reaches is this one: it never answers, and it never stops. -/
example {Ξ : Stack} (h : Star (SStep Pn) [b] Ξ) : Ξ = [b] := by
  induction h with
  | refl => rfl
  | tail _ hs ih => subst ih; exact only_itself hs

end R31

/-! ### R33. An aggregate over a traversal that does not end

`pred r : −int` with `r(x) :- (x = 1) . 0` and `r(x) :- ¬lead(0) . (x = 2) . 0`, `pred nr :
−int` with `nr(n) :- (n = count{x:int | r(x)}) . 0`, and the query `nr(n)`. The traversal of
`r(x)` yields `x = 1` and then stands at a divergent node; it is infinite, and S-AGG steps
to itself. If it stopped instead, the answers so far would give `n = 1`, which is not in
the model (it has `r(1)` and `r(2)`). -/

namespace R33

def rq : PredSym := .user (.plain "r")

/-- The fixture with the outcome of the level below: the traversal of `r(x)` is infinite. -/
def Pa : Program :=
  { Pd with
    collects := fun p _ _ => match p with
      | .user r => if r.sym = "r" then .infinite else .exhausted []
      | .builtin _ => .exhausted [] }

/-- `nr(n)` at its aggregate: `n` is variable 1, the tuple variable `x` variable 2. -/
def b : Branch := ([.var 1], .agg .count (.var 1) [(2, int)] rq [.var 2] .nil)

example : SStep Pa [b] [b] := .aggDiv (fun x hx => by simpa [Term.varsL, Term.vars] using hx) rfl

theorem only_itself {Ξ : Stack} (h : SStep Pa [b] Ξ) : Ξ = [b] := by
  cases h with
  | aggVal _ h₂ _ _ => cases h₂
  | aggNone _ h₂ _ => cases h₂
  | aggDiv => rfl

/-- No answer: in particular not `n = 1`. -/
example {Ξ : Stack} (h : Star (SStep Pa) [b] Ξ) : Ξ = [b] := by
  induction h with
  | refl => rfl
  | tail _ hs ih => subst ih; exact only_itself hs

end R33

end StreamLog
