/-
StreamLog v0.13.2: static regression cases for the constructs of v0.13 in the shared
syntax and typing (W6 slice 4a), as tests of the definitions before the proofs that use
them. Each case states the correct behaviour, and a wrong one as a negative fact.

* The promise variables `ȳ` of a receive `k(x; ȳ)` are binders: they are no free
  capabilities (`Proc.fcaps`, as Lemma 2(iii) needs: `fcaps(P) = dom Π`), and a capability
  substitution leaves them alone (`Proc.csubst` erases them, as `Proc.subst` erases `x`).
* A receive with a promise puts the promise into `Π` under its binder: the body must
  fulfil it, so a body `0` is not typed.
* `(ν c c⁺ c⁻)` types its three names: a send on the send end is typed, a receive on the
  send end is not.
-/
import StreamLog.Regression

namespace StreamLog

namespace R13

open Fx

def c : Name := 200
def cp : Name := 201
def cm : Name := 202
def φ : Name := 203
def x : Var := 20
def y : Var := 21

/-- `c⁻(x; y) . y! := 7 . 0`: receive a message with one promise and fulfil it. -/
def P : Proc := .recvc (.name cm) x [y] (.act (.bind (.pvar y) (lit 7)) .nil)

/-- The promise variable `y` is bound by the receive: not a free capability. -/
example : P.fcaps = [] := by decide
example : Cap.pvar y ∉ P.fcaps := by decide
/-- Unbound, the same fulfilment has `y` free. -/
example : (Proc.act (.bind (.pvar y) (lit 7)) .nil).fcaps = [.pvar y] := by decide

/-- A capability substitution for `y` does not reach the bound `y`, and does reach a free
one. -/
def ρ : CapSubst := fun z => if z = y then some (.fut φ) else none
example : P.csubst ρ = P := rfl
example : (Proc.act (.bind (.pvar y) (lit 7)) .nil).csubst ρ =
    .act (.bind (.fut φ) (lit 7)) .nil := rfl

/-- `cm : c⁻` of messages `int` with one promise of `int`. -/
def Δ₁ : NCtx := NCtx.empty.ext cm (.rcv (.msg int [int]))

/-- The receive takes the promise into `Π` under `y`, and the body fulfils it. -/
example : Typed D0 noObl Ctx.empty Δ₁ PCtx.empty P := by
  refine .recvc (τ := int) (σs := [int]) (Or.inr (.rcvEnd rfl)) (gr_name _ _) rfl rfl
    (fun z hz => ?_) (by decide) rfl (fun _ _ h => by cases h) ?_
  · rw [List.mem_singleton.mp hz]; exact ⟨rfl, rfl⟩
  refine .bind rfl (.const (by constructor)) (gr_const _ _) (.nil (fun _ h => h.elim) ?_)
  intro v
  by_cases h : v = .pvar y
  · rw [h, PCtx.erase_same]
  · rw [PCtx.erase_other h]
    show (PCtx.empty.ins (.pvar y) int) v = none
    rw [PCtx.ins_other _ h]
    rfl

/-- A receive that drops the promise is not typed: `y` stays in `Π` at its `0`. -/
example : ¬ Typed D0 noObl Ctx.empty Δ₁ PCtx.empty (.recvc (.name cm) x [y] .nil) := by
  intro h
  cases h with
  | @recvc _ _ _ _ _ _ _ σs _ _ _ _ _ _ _ hlen _ hP =>
    cases σs with
    | nil => cases hlen
    | cons σ σs' =>
      cases hP with
      | nil _ hpi =>
        have e := hpi (.pvar y)
        change (PCtx.empty.ins (.pvar y) σ) (.pvar y) = none at e
        rw [PCtx.ins_same] at e
        cases e

/-- `(ν c c⁺ c⁻ : int, 1) c⁺⟨1⟩ . 0`: a send on the send end. -/
example : Typed D0 noObl Ctx.empty NCtx.empty PCtx.empty
    (.newce c cp cm int 1 (.act (.sendc (.name cp) (lit 1) []) .nil)) := by
  refine .newce rfl rfl rfl (by decide) (by decide) (by decide) ?_
  exact .sendc (τ := int) (σs := []) (Or.inr (.sndEnd rfl)) (gr_name _ _)
    (.const (by constructor)) (gr_const _ _) List.nodup_nil rfl
    (fun _ _ h => absurd h List.not_mem_nil) (.nil (fun _ h => h.elim) (fun _ => rfl))

/-- The world inside that `ν`. -/
def Δ₂ : NCtx := ((NCtx.empty.ext c (.ch int)).ext cp (.snd int)).ext cm (.rcv int)

/-- A receive on the send end is not typed: (recv) asks for a channel or a receive end. -/
example : ¬ Typed D0 noObl Ctx.empty Δ₂ PCtx.empty (.recvc (.name cp) x [] .nil) := by
  intro h
  have e' : Δ₂ cp = some (.snd int) := rfl
  cases h with
  | recvc hk _ _ _ _ _ _ _ _ =>
    rcases hk with hk | hk
    · cases hk with
      | chan e => rw [e'] at e; cases e
    · cases hk with
      | rcvEnd e => rw [e'] at e; cases e

end R13

end StreamLog
