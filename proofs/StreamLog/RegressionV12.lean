/-
# Regression cases of specification v0.12 (§4.5)

The goals of v0.12: a negated call `¬p(ū)` and an aggregate `(d = k{z̄:τ̄ | p(ū)})`
(§1.4). This module holds the cases about the syntax; R31 to R34, about the search rules
S-NOT and S-AGG (§3.4), come with those rules, before the proofs that use them.
-/
import StreamLog.Regression
import StreamLog.Dynamic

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

end StreamLog
