/-
StreamLog v0.10.1, §4.5: the static regression cases, as tests of the
definitions. They come before every proof in the import order (§4.5: a
mechanization "should contain each as a test of its definitions before any
proof is attempted").

Encoded here: R1–R6, R9–R11, R14, R17, R18, R22. Each case states the correct
behaviour, and the wrong behaviour of its table row as a negative fact, so
that a definition with the bug of that row no longer type-checks this file.

R7, R8, R12, R13, R15, R16, R19–R21 concern finiteness of stores, search
traversals and configuration typing; they belong to the second milestone.
-/
import StreamLog.Basic

namespace StreamLog

/-! ### Fixture -/

namespace Fx

def int : Ty := .base .int
def str : Ty := .base .string
def src : Name := 100
def out : Name := 101
/-- clause parameters and a clause-local variable -/
def n₀ : Var := 10
def y₀ : Var := 11
def z₀ : Var := 12

def lit (n : Int) : Term := .const (.int n)
def slit (s : String) : Term := .const (.str s)

/-- `Ext: src : ch(int), out : ch(int)` -/
def Δ₀ : NCtx := (NCtx.empty.ext src (.ch int)).ext out (.ch int)

/-- `k(n) :- (∃z:int) (z = 0) . 0` -/
def kBody : Proc := .ex z₀ int (.act (.unify (.var z₀) (lit 0)) .nil)
/-- `make(y) :- (y = 7) . 0` -/
def makeBody : Proc := .act (.unify (.var y₀) (lit 7)) .nil
/-- `q(y) :- (y = 7) . src(z) . 0` -/
def qBody : Proc := .act (.unify (.var y₀) (lit 7)) (.act (.recv (.name src) z₀) .nil)
/-- `skip(n) :- 0` -/
def skipBody : Proc := .nil
/-- `emit(n) :- out⟨n⟩ . 0` -/
def emitBody : Proc := .act (.send (.name out) (.var n₀)) .nil

def D0 : Decls where
  dataParams := fun _ => none
  constOf := fun _ => none
  conSig := fun _ => none
  predSig := fun _ => none
  procSig := fun q =>
    if q = "k" then some [.val .inp int]
    else if q = "make" then some [.val .out int]
    else if q = "q" then some [.val .out int]
    else if q = "skip" then some [.val .inp int]
    else if q = "emit" then some [.val .inp int]
    else none
  gpuEligible := fun _ => False
  ext := Δ₀
  procClause := fun q =>
    if q = "k" then some ([n₀], kBody)
    else if q = "make" then some ([y₀], makeBody)
    else if q = "q" then some ([y₀], qBody)
    else if q = "skip" then some ([n₀], skipBody)
    else if q = "emit" then some ([n₀], emitBody)
    else none
  builtinSig := fun _ => none

/-- the empty obligation -/
def noObl : VSet := fun _ => False

theorem gr_const (Γ : Ctx) (a : Const) : Γ.gr (.const a) := fun x hx => by
  simp [Term.vars] at hx

theorem gr_name (Γ : Ctx) (n : Name) : Γ.gr (.name n) := fun x hx => by
  simp [Term.vars] at hx

theorem gr_var {Γ : Ctx} {x : Var} (h : Γ.isG x = true) : Γ.gr (.var x) := fun y hy => by
  simp [Term.vars] at hy; subst hy; exact h

theorem not_gr_var {Γ : Ctx} {x : Var} (h : Γ.isG x = false) : ¬ Γ.gr (.var x) := fun hg => by
  have := hg x (by simp [Term.vars]); rw [h] at this; cases this

/-- `0` under the empty obligation and the empty linear context. -/
theorem typed_nil {D : Decls} {Γ : Ctx} {Δ : NCtx} : Typed D noObl Γ Δ PCtx.empty .nil :=
  .nil (fun _ h => h.elim) (fun _ => rfl)

/-- A constant of type `int` is not of type `string`, and so on. -/
theorem const_ty {D : Decls} {Δ : NCtx} {Γ : Ctx} {a : Const} {τ : Ty}
    (h : HasTy D Δ Γ (.const a) τ) : D.ConstTy a τ := by
  cases h with | const h => exact h

theorem var_ty {D : Decls} {Δ : NCtx} {Γ : Ctx} {x : Var} {τ : Ty}
    (h : HasTy D Δ Γ (.var x) τ) : ∃ m, Γ x = some (τ, m) := by
  cases h with | var h => exact ⟨_, h⟩

end Fx

open Fx

/-! ### R1. Lemma 4(iii): a representative of the step, not every one

`P = (∃z:int) (z = 0) . 0`, `Γ = {a : stringᵘ}`, `Γ' = {r : stringᵘ}`,
`ρ = [a ↦ r]`; step R-EXISTS. -/
namespace R1

def a : Var := 0
def r : Var := 1
def z : Var := 2
def z' : Var := 3
def Γ : Ctx := Ctx.empty.ext a str .u
def Γ' : Ctx := Ctx.empty.ext r str .u
def ρ : Subst := Subst.single a (.var r)
def P : Proc := .ex z int (.act (.unify (.var z) (lit 0)) .nil)

/-- `P` is typed under `Γ` by weakening; `a` does not occur in it. -/
example : Typed D0 noObl Γ NCtx.empty PCtx.empty P := by
  refine .ex (by decide) rfl ?_
  refine .unify (τ := int) (.var (m := .u) (by decide)) (.const (by constructor)) ?_
  exact typed_nil

example : P.subst ρ = P := rfl

theorem real : Realizes D0 NCtx.empty PCtx.empty ρ Γ Γ' where
  dom_eq := by
    intro x
    simp only [ρ, Γ, Subst.single, Ctx.ext, Ctx.empty]
    by_cases h : x = a <;> simp [h]
  allU := by
    intro x τ m h
    simp only [Γ', Ctx.ext, Ctx.empty] at h
    split at h <;> simp_all
  mixed := fun _ _ => rfl
  ground := by
    intro x τ h
    simp only [Γ, Ctx.ext, Ctx.empty] at h
    split at h <;> simp_all
  unbound := by
    intro x τ h
    simp only [Γ, Ctx.ext, Ctx.empty] at h
    split at h
    · next hx =>
      subst hx
      simp at h
      subst h
      exact .var (m := .u) (by decide)
    · simp at h

/-- Correct: the lifted step chooses a variable outside `dom Γ'`, and the
realization extends to `[a ↦ r, z ↦ z']` over `{r : stringᵘ, z' : intᵘ}`. -/
example : Realizes D0 NCtx.empty PCtx.empty (ρ.upd z (.var z'))
    (Γ.ext z int .u) (Γ'.ext z' int .u) where
  dom_eq := by
    intro x
    have haz : a ≠ z := by decide
    by_cases h : x = z
    · subst h; simp [Subst.upd, Ctx.ext]
    · by_cases h' : x = a
      · subst h'; simp [ρ, Γ, Subst.single, Subst.upd, Ctx.ext, haz]
      · simp [ρ, Γ, Subst.single, Subst.upd, Ctx.ext, Ctx.empty, h, h']
  allU := by
    intro x τ m h
    simp only [Γ', Ctx.ext, Ctx.empty] at h
    split at h
    · simp_all
    · split at h <;> simp_all
  mixed := fun _ _ => rfl
  ground := by
    intro x τ h
    simp only [Γ, Ctx.ext, Ctx.empty] at h
    split at h
    · simp_all
    · split at h <;> simp_all
  unbound := by
    intro x τ h
    simp only [Γ, Ctx.ext, Ctx.empty] at h
    split at h
    · next hx =>
      subst hx
      simp at h
      subst h
      exact .var (m := .u) (by decide)
    · split at h
      · next hx =>
        subst hx
        simp at h
        subst h
        exact .var (m := .u) (by decide)
      · simp at h

/-- Wrong: choosing `r`, which is fresh for the process only, gives `a ↦ r`
and `z ↦ r`; no residual context types `r` both as `string` and as `int`. -/
example : ¬ ∃ Γ'' : Ctx, Realizes D0 NCtx.empty PCtx.empty (ρ.upd z (.var r))
    (Γ.ext z int .u) Γ'' := by
  rintro ⟨Γ'', h⟩
  have h1 := h.unbound a str (by decide)
  have h2 := h.unbound z int (by decide)
  have e1 : (ρ.upd z (.var r)).app a = .var r := rfl
  have e2 : (ρ.upd z (.var r)).app z = .var r := rfl
  rw [e1] at h1; rw [e2] at h2
  obtain ⟨m1, h1⟩ := var_ty h1
  obtain ⟨m2, h2⟩ := var_ty h2
  rw [h1] at h2; cases h2

end R1

/-! ### R2. Corollary 1.1: the new variable of a step and the tracked entry

`Γ = {x : stringᵘ}`, `k(0) . 0` with `k(n) :- (∃z:int) (z = 0) . 0`. -/
namespace R2

def x : Var := 0
def z' : Var := 1
def Γ : Ctx := Ctx.empty.ext x str .u

/-- The call is typed under `Γ` although `x` does not occur in it. -/
example : Typed D0 noObl Γ Δ₀ PCtx.empty (.act (.call (.plain "k") [.tm (lit 0)]) .nil) := by
  refine .call (sig := [.val .inp int]) (.plain rfl)
    (.val (.const (by constructor)) (fun _ => gr_const _ _) .nil) (by simp [pCaps]) (by simp [pCaps]) ?_
  exact .nil (fun _ h => h.elim) (fun w => by simp [PCtx.eraseL])

/-- R-PROC: the expansion is the clause body. -/
example : expand [n₀] kBody [.tm (lit 0)] .nil = kBody := rfl

example : Typed D0 noObl Γ Δ₀ PCtx.empty kBody := by
  refine .ex (by decide) rfl ?_
  refine .unify (τ := int) (.var (m := .u) (by decide)) (.const (by constructor)) ?_
  exact typed_nil

/-- Correct: R-EXISTS picks a variable outside the tracked tuple; the entry
`x : string` is left alone. -/
example : Typed D0 noObl (Γ.ext z' int .u) Δ₀ PCtx.empty
    (.act (.unify (.var z') (lit 0)) .nil) := by
  refine .unify (τ := int) (.var (m := .u) (by decide)) (.const (by constructor)) ?_
  exact typed_nil

/-- Wrong: picking `x` itself. The process `(x = 0) . 0` identifies the
tracked `string` entry with the unrelated local of type `int`. -/
example : ¬ Typed D0 noObl Γ Δ₀ PCtx.empty (.act (.unify (.var x) (lit 0)) .nil) := by
  intro h
  cases h with
  | unify h1 h2 _ =>
    obtain ⟨m, h1⟩ := var_ty h1
    have h2 := const_ty h2
    have e : Γ x = some (str, Mode.u) := by decide
    rw [e] at h1
    cases h2 <;> cases h1

/-- The same choice written as a binder is rejected by (exists): the binder
is not fresh for `Γ`. -/
example : ¬ Typed D0 noObl Γ Δ₀ PCtx.empty
    (.ex x int (.act (.unify (.var x) (lit 0)) .nil)) := by
  intro h
  cases h with
  | ex h1 _ _ => exact absurd h1 (by decide)

/-- The unifier of the wrong representative turns the tracked entry of type
`string` into the integer `0`. -/
example : ¬ HasTy D0 Δ₀ Γ ((Subst.single x (lit 0)).app x) str := by
  intro h
  have h := const_ty (a := .int 0) h
  cases h

end R2

/-! ### R3. Corollary 1.1: the return map is a composite, not a restriction

`make(x) . 0` with `make(y) :- (y = 7) . 0`; the intermediate task written
`(x = 7) . 0` or `(z = 7) . 0`. -/
namespace R3

def x : Var := 0
def z : Var := 1

example : expand [y₀] makeBody [.tm (.var x)] .nil = .act (.unify (.var x) (lit 7)) .nil := rfl

/-- the two representatives of the intermediate task, as maps on the entry
variable `x` -/
def ρx : Subst := Subst.single x (.var x)
def ρz : Subst := Subst.single x (.var z)
/-- their unifiers -/
def θx : Subst := Subst.single x (lit 7)
def θz : Subst := Subst.single z (lit 7)

/-- Correct: both representatives give the return map `[x ↦ 7]`. -/
example : (ρx ;ₛ θx).app x = lit 7 := rfl
example : (ρz ;ₛ θz).app x = lit 7 := rfl

/-- literal restriction of a substitution to a set of variables -/
def restrictTo (θ : Subst) (xs : List Var) : Subst := fun y => if y ∈ xs then θ y else none

/-- Wrong: restricting the unifier `[z ↦ 7]` literally to `x` loses the binding. -/
example : (restrictTo θz [x]).app x = .var x := rfl

end R3

/-! ### R4. The mode of a residual variable in `Γθ`

`Γ = {x : intᵍ, y : intᵘ}`, `P = out⟨x⟩ . 0`, `θ = [x ↦ y]`. -/
namespace R4

def x : Var := 0
def y : Var := 1
def Γ : Ctx := (Ctx.empty.ext x int .g).ext y int .u
def θ : Subst := Subst.single x (.var y)
def θ' : Subst := Subst.single y (.var x)
def P : Proc := .act (.send (.name out) (.var x)) .nil

example : Typed D0 noObl Γ Δ₀ PCtx.empty P := by
  refine .send (τ := int) (.chan (by decide)) (gr_name _ _) (.var (m := .g) (by decide))
    (gr_var (by decide)) typed_nil

/-- Correct: `Γθ = {y : intᵍ}`; `y` is in the image of the ground `x`. -/
theorem act_eq : Γ.act θ = Ctx.empty.ext y int .g := by
  funext v
  by_cases hy : v = y
  · subst hy
    rw [Ctx.ext_same]
    exact Ctx.act_eq_some.mpr ⟨rfl, ⟨.u, rfl⟩,
      ⟨fun _ => ⟨x, int, rfl, by show y ∈ [y]; simp⟩, fun _ => rfl⟩⟩
  · rw [Ctx.ext_other _ _ hy]
    apply Ctx.act_eq_none.mpr
    by_cases hx : v = x
    · left; subst hx; simp [θ]
    · right; simp [Γ, Ctx.ext, hx, hy]

example : P.subst θ = .act (.send (.name out) (.var y)) .nil := rfl

/-- … and the image `out⟨y⟩ . 0` is typed under it. -/
example : Typed D0 noObl (Γ.act θ) Δ₀ PCtx.empty (P.subst θ) := by
  rw [act_eq]
  refine .send (τ := int) (.chan (by decide)) (gr_name _ _) (.var (m := .g) (by decide))
    (gr_var (by decide)) typed_nil

/-- Wrong: keeping `y`'s old mode `ᵘ` makes the image untypable. -/
example : ¬ Typed D0 noObl (Ctx.empty.ext y int .u) Δ₀ PCtx.empty (P.subst θ) := by
  intro h
  cases h with
  | send _ _ _ hg _ => exact not_gr_var (by decide) hg

/-- The other representative of `mgu(x, y)` gives `{x : intᵍ}`; the two
results differ by the renaming that relates the representatives. -/
example : Γ.act θ' = Ctx.empty.ext x int .g := by
  funext v
  by_cases hx : v = x
  · subst hx
    rw [Ctx.ext_same]
    exact Ctx.act_eq_some.mpr ⟨rfl, ⟨.g, rfl⟩,
      ⟨fun _ => ⟨x, int, rfl, by show x ∈ [x]; simp⟩, fun _ => rfl⟩⟩
  · rw [Ctx.ext_other _ _ hx]
    apply Ctx.act_eq_none.mpr
    by_cases hy : v = y
    · left; subst hy; simp [θ']
    · right; simp [Γ, Ctx.ext, hx, hy]

end R4

/-! ### R5. A realization is not an admissible substitution; `ρ ; θ`

`ρ = [x ↦ z]` from `{x : intᵘ}` to `{z : intᵘ}`, `P = (x = 0) . 0`, step
with `θ = [z ↦ 0]`. -/
namespace R5

def x : Var := 0
def z : Var := 1
def Γ : Ctx := Ctx.empty.ext x int .u
def Γ' : Ctx := Ctx.empty.ext z int .u
def ρ : Subst := Subst.single x (.var z)
def θ : Subst := Subst.single z (lit 0)
def P : Proc := .act (.unify (.var x) (lit 0)) .nil

/-- `ρ` is a realization … -/
example : Realizes D0 NCtx.empty PCtx.empty ρ Γ Γ' where
  dom_eq := by
    intro v
    simp only [ρ, Γ, Subst.single, Ctx.ext, Ctx.empty]
    by_cases h : v = x <;> simp [h]
  allU := by
    intro v τ m h
    simp only [Γ', Ctx.ext, Ctx.empty] at h
    split at h <;> simp_all
  mixed := fun _ _ => rfl
  ground := by
    intro v τ h
    simp only [Γ, Ctx.ext, Ctx.empty] at h
    split at h <;> simp_all
  unbound := by
    intro v τ h
    simp only [Γ, Ctx.ext, Ctx.empty] at h
    split at h
    · next hv =>
      subst hv
      simp at h
      subst h
      exact .var (m := .u) (by decide)
    · simp at h

/-- … but is not admissible for its source context: it introduces `z` (A2). -/
example : ¬ Admissible D0 NCtx.empty Γ ρ := fun h =>
  (h.a2 x (.var z) rfl z (by simp [Term.vars])).1 (by decide)

example : P.subst ρ = .act (.unify (.var z) (lit 0)) .nil := rfl

/-- Correct: after the step, `ρ ; θ = [x ↦ 0]`, with domain `{x}`. -/
example : (ρ ;ₛ θ) x = some (lit 0) := rfl
example : (ρ ;ₛ θ) z = none := rfl

/-- Wrong: the ordinary composite `ρθ` also binds `z`, which is outside the
context `{x : intᵍ}` that the composite has to realize. -/
example : (ρ.comp θ) z = some (lit 0) := rfl

theorem act_empty : ∀ v, Γ'.act θ v = none := by
  intro v
  apply Ctx.act_eq_none.mpr
  by_cases hz : v = z
  · left; subst hz; simp [θ]
  · right; simp [Γ', Ctx.ext, hz]

/-- `ρ ; θ` realizes the continuation context `Γ ⊕ [x = 0] = {x : intᵍ}`
over the residual context `Γ'θ`, which is empty. -/
example : Realizes D0 NCtx.empty PCtx.empty (ρ ;ₛ θ)
    (Γ.markEq (.var x) (lit 0)) (Γ'.act θ) where
  dom_eq := by
    intro v
    by_cases h : v = x
    · subst h; decide
    · have e1 : (ρ ;ₛ θ) v = none := by simp [Subst.seq, ρ, Subst.single, h]
      have e2 : Γ.markEq (.var x) (lit 0) v = none := by
        rw [Ctx.markEq_of_ground (t₁ := .var x) (t₂ := lit 0) (Or.inr (gr_const Γ (.int 0)))]
        exact Ctx.mark_eq_none.mpr (by simp [Γ, Ctx.ext, h])
      simp [e1, e2]
  allU := by
    intro v τ m h
    rw [act_empty v] at h; cases h
  mixed := fun _ _ => rfl
  ground := by
    intro v τ h
    by_cases hv : v = x
    · subst hv
      have e : Γ.markEq (.var x) (lit 0) x = some (int, Mode.g) := by decide
      rw [e] at h
      cases h
      exact .const (by constructor)
    · have e2 : Γ.markEq (.var x) (lit 0) v = none := by
        rw [Ctx.markEq_of_ground (t₁ := .var x) (t₂ := lit 0) (Or.inr (gr_const Γ (.int 0)))]
        exact Ctx.mark_eq_none.mpr (by simp [Γ, Ctx.ext, hv])
      rw [e2] at h; cases h
  unbound := by
    intro v τ h
    by_cases hv : v = x
    · subst hv
      have e : Γ.markEq (.var x) (lit 0) x = some (int, Mode.g) := by decide
      rw [e] at h
      cases h
    · have e2 : Γ.markEq (.var x) (lit 0) v = none := by
        rw [Ctx.markEq_of_ground (t₁ := .var x) (t₂ := lit 0) (Or.inr (gr_const Γ (.int 0)))]
        exact Ctx.mark_eq_none.mpr (by simp [Γ, Ctx.ext, hv])
      rw [e2] at h; cases h

end R5

/-! ### R6. A realization must keep `dom Γ'` apart from `pv(Π)`

`Γ = {x : intᵘ}`, `Π = {u : prom(int)}`, `P = (x = 0) . (u := 0) . 0`,
`Γ' = {u : intᵘ}`, `ρ = [x ↦ u]`. -/
namespace R6

def x : Var := 0
def u : Var := 1
def Γ : Ctx := Ctx.empty.ext x int .u
def Γ' : Ctx := Ctx.empty.ext u int .u
def Pi : PCtx := PCtx.empty.ins (.pvar u) int
def ρ : Subst := Subst.single x (.var u)
def P : Proc := .act (.unify (.var x) (lit 0)) (.act (.bind (.pvar u) (lit 0)) .nil)

example : Typed D0 noObl Γ NCtx.empty Pi P := by
  refine .unify (τ := int) (.var (m := .u) (by decide)) (.const (by constructor)) ?_
  refine .bind (τ := int) (by decide) (.const (by constructor)) (gr_const _ _) ?_
  exact .nil (fun _ h => h.elim) (fun w => by
    by_cases h : w = .pvar u <;> simp [PCtx.erase, Pi, PCtx.ins, h])

example : WF noObl Γ Pi where
  obl := fun _ h => h.elim
  mixed := by
    intro v h
    by_cases hv : v = x
    · subst hv; decide
    · exact absurd (by simp [Γ, Ctx.ext, hv]) h

/-- Correct: `ρ` is **not** a realization for `Π`. -/
example : ¬ Realizes D0 NCtx.empty Pi ρ Γ Γ' := fun h =>
  absurd (h.mixed u (by decide)) (by decide)

example : P.subst ρ = .act (.unify (.var u) (lit 0)) (.act (.bind (.pvar u) (lit 0)) .nil) := rfl

/-- Wrong: without that condition `ρ` would be accepted, and `Pρ` uses `u` as
a value variable and as a promise variable. The rules alone do not reject
the result; the well-formedness of the judgment does. -/
example : Typed D0 noObl Γ' NCtx.empty Pi (P.subst ρ) := by
  refine .unify (τ := int) (.var (m := .u) (by decide)) (.const (by constructor)) ?_
  refine .bind (τ := int) (by decide) (.const (by constructor)) (gr_const _ _) ?_
  exact .nil (fun _ h => h.elim) (fun w => by
    by_cases h : w = .pvar u <;> simp [PCtx.erase, Pi, PCtx.ins, h])

example : ¬ WF noObl Γ' Pi := fun h =>
  absurd (h.mixed u (by decide)) (by decide)

end R6

/-! ### R9. Lemma 2(ii): the obligation of the continuation must be in scope

`Γ = ∅`, `B = src(z) . 0` with `src : ch(int)`, `P = 0`, `O_P = {z}`. -/
namespace R9

def z : Var := 0
def w : Var := 1
def OP : VSet := fun v => v = z
def B : Proc := .act (.recv (.name src) z) .nil
def Bw : Proc := .act (.recv (.name src) w) .nil

example : B ▹ .nil = B := rfl

/-- `P = 0` passes the exit test for `O_P`: the exit context has `z : intᵍ`. -/
example : Typed D0 OP (Ctx.empty.ext z int .g) Δ₀ PCtx.empty .nil :=
  .nil (fun v h => by subst h; decide) (fun _ => rfl)

/-- Correct: the lemma does not apply, `O_P ⊄ dom Γ`; the judgment
`{z};∅;Δ;∅ ⊢ src(z) . 0` is not well-formed. -/
example : ¬ WF OP Ctx.empty PCtx.empty := fun h => h.obl z rfl rfl

/-- Wrong: read without the scope condition, the rules let a body-local
binder discharge the obligation by its spelling … -/
example : Typed D0 OP Ctx.empty Δ₀ PCtx.empty (B ▹ .nil) :=
  .recv (τ := int) (.chan (by decide)) (gr_name _ _) rfl rfl (fun _ _ h => by cases h)
    (.nil (fun v h => by subst h; decide) (fun _ => rfl))

/-- … and with `src(w) . 0`, which is the same body, the same test fails. -/
example : ¬ Typed D0 OP Ctx.empty Δ₀ PCtx.empty (Bw ▹ .nil) := by
  intro h
  cases h with
  | recv _ _ _ _ _ h =>
    cases h with
    | nil ho _ =>
      have hzw : z ≠ w := by decide
      have := ho z rfl
      simp [Ctx.isG, Ctx.ext, hzw] at this

end R9

/-! ### R10. Lemma 4(iii-b): a value for a binder leaves the residual context alone

`Γ = Γ' = ∅`, empty realization, `src(z) . out⟨z⟩ . 0`, input `7`. -/
namespace R10

def z : Var := 0
def P₁ : Proc := .act (.send (.name out) (.var z)) .nil
def P : Proc := .act (.recv (.name src) z) P₁

example : Typed D0 noObl Ctx.empty Δ₀ PCtx.empty P :=
  .recv (τ := int) (.chan (by decide)) (gr_name _ _) rfl rfl (fun _ _ h => by cases h)
    (.send (τ := int) (.chan (by decide)) (gr_name _ _) (.var (m := .g) (by decide))
      (gr_var (by decide)) typed_nil)

/-- Correct: the residual context stays `∅`, and the realization of
`{z : intᵍ}` is the empty realization extended by `z ↦ 7`. -/
example : Realizes D0 Δ₀ PCtx.empty (Subst.empty.upd z (lit 7))
    (Ctx.empty.ext z int .g) Ctx.empty where
  dom_eq := by
    intro v
    by_cases h : v = z <;> simp [Subst.upd, Subst.empty, Ctx.ext, h]
  allU := fun _ _ _ h => by cases h
  mixed := fun _ _ => rfl
  ground := by
    intro v τ h
    by_cases hv : v = z
    · subst hv
      rw [Ctx.ext_same] at h
      cases h
      exact .const (by constructor)
    · rw [Ctx.ext_other _ _ hv] at h; cases h
  unbound := by
    intro v τ h
    by_cases hv : v = z
    · subst hv; rw [Ctx.ext_same] at h; cases h
    · rw [Ctx.ext_other _ _ hv] at h; cases h

example : P₁.subst (Subst.empty.upd z (lit 7)) = .act (.send (.name out) (lit 7)) .nil := rfl

example : Typed D0 noObl Ctx.empty Δ₀ PCtx.empty (P₁.subst (Subst.empty.upd z (lit 7))) :=
  .send (τ := int) (.chan (by decide)) (gr_name _ _) (.const (by constructor)) (gr_const _ _) typed_nil

/-- Wrong: describing the residual context as `Γ'θ` with `θ = [z ↦ 7]`.
`θ` is not admissible for `Γ' = ∅`: `z ∉ dom Γ'`, against (A1). -/
example : ¬ Admissible D0 Δ₀ Ctx.empty (Subst.single z (lit 7)) := fun h =>
  h.a1 z (by simp) rfl

end R10

/-! ### R11. Lemma 4(iii-b): the binder must be fresh for the residual context

`Γ = {x : stringᵘ}`, `Γ' = {z : stringᵘ}`, `ρ = [x ↦ z]`,
`P = src(z) . (x = "ok") . 0` with `src : ch(int)`, input `7`. -/
namespace R11

def x : Var := 0
def z : Var := 1
def w : Var := 2
def Γ : Ctx := Ctx.empty.ext x str .u
def Γ' : Ctx := Ctx.empty.ext z str .u
def ρ : Subst := Subst.single x (.var z)
def P₁ : Proc := .act (.unify (.var x) (slit "ok")) .nil
/-- `P` as written: its binder `z` is fresh for `Γ` and collides with `Γ'` -/
def P : Proc := .act (.recv (.name src) z) P₁
/-- the same process with the binder renamed apart from `dom Γ'` -/
def Pw : Proc := .act (.recv (.name src) w) P₁

/-- The typing of `P` keeps its binder apart from `dom Γ` only. -/
example : Typed D0 noObl Γ Δ₀ PCtx.empty P :=
  .recv (τ := int) (.chan (by decide)) (gr_name _ _) (by decide) rfl (fun _ _ h => by cases h)
    (.unify (τ := str) (.var (m := .u) (by decide)) (.const (by constructor)) typed_nil)

example : ¬ P.BindersApart Γ' := fun h => absurd (h z (by simp [P, Proc.bv, Action.bv])) (by decide)

example : Pw.BindersApart Γ' := by
  intro v hv
  simp [Pw, P₁, Proc.bv, Action.bv] at hv
  subst hv; decide

/-- Correct: the realized process is `src(w) . (z = "ok") . 0`; after the
input `7` the successor is `(z = "ok") . 0`, typed under the unchanged
residual context `{z : stringᵘ}`, and the realization is `[x ↦ z, w ↦ 7]`. -/
example : Pw.subst ρ = .act (.recv (.name src) w) (.act (.unify (.var z) (slit "ok")) .nil) := rfl

example : P₁.subst (ρ.upd w (lit 7)) = .act (.unify (.var z) (slit "ok")) .nil := rfl

example : Typed D0 noObl Γ' Δ₀ PCtx.empty (P₁.subst (ρ.upd w (lit 7))) :=
  .unify (τ := str) (.var (m := .u) (by decide)) (.const (by constructor)) typed_nil

/-- Wrong: with the source spelling of the binder, `P₁ρ[z ↦ 7]` is
`(7 = "ok") . 0`: the value is substituted for a residual variable. It is
not the successor of any step, and it is not typable. -/
example : (P₁.subst ρ).subst (Subst.single z (lit 7)) =
    .act (.unify (lit 7) (slit "ok")) .nil := rfl

example : ¬ Typed D0 noObl Γ' Δ₀ PCtx.empty (.act (.unify (lit 7) (slit "ok")) .nil) := by
  intro h
  cases h with
  | unify h1 h2 _ =>
    have h1 := const_ty h1
    have h2 := const_ty h2
    cases h1 <;> cases h2

end R11

/-! ### R14. Lemma 2ₚ: pure composition extends the obligation

`B = (∃z:int) (z = 1) . 0` and a continuation `G` with `O_G;Γ_l;Δ ⊢ₚ G` at
the exit of `B`. Here `Γ = {y : intᵘ}`, `G = (y = 2) . 0`, `O_G = {y}`. -/
namespace R14

def y : Var := 0
def z : Var := 1
def Γ : Ctx := Ctx.empty.ext y int .u
def OG : VSet := fun v => v = y
def B : Goal := .ex z int (.unify (.var z) (lit 1) .nil)
def G : Goal := .unify (.var y) (lit 2) .nil
/-- the exit context of `B` -/
def Γl : Ctx := (Γ.ext z int .u).markEq (.var z) (lit 1)

example : PTyped D0 NCtx.empty noObl Γ B := by
  refine .ex (by decide) ?_
  refine .unify (τ := int) (.var (m := .u) (by decide)) (.const (by constructor)) ?_
  exact .nil (fun v h => by
    rcases h with h | h
    · exact h.elim
    · subst h; decide)

/-- `G` is typed at the exit of `B` with its own obligation `O_G`. -/
example : PTyped D0 NCtx.empty OG Γl G := by
  refine .unify (τ := int) (.var (m := .u) (by decide)) (.const (by constructor)) ?_
  exact .nil (fun v h => by subst h; decide)

example : B ▹ₚ G = .ex z int (.unify (.var z) (lit 1) (.unify (.var y) (lit 2) .nil)) := rfl

/-- Correct: `B ▹ G` is typed with obligation `O_G`; (p-exists) needs `G`
under `O_G ∪ {z}`, which holds because `z` is ground at the exit. -/
example : PTyped D0 NCtx.empty OG Γ (B ▹ₚ G) := by
  refine .ex (by decide) ?_
  refine .unify (τ := int) (.var (m := .u) (by decide)) (.const (by constructor)) ?_
  refine .unify (τ := int) (.var (m := .u) (by decide)) (.const (by constructor)) ?_
  exact .nil (fun v h => by
    rcases h with h | h
    · subst h; decide
    · subst h; decide)

/-- What distinguishes the pure judgment: (p-exists) adds the bound variable
to the obligation, (exists) does not. A local that is never grounded is
ill-moded as a pure goal and fine as a process. -/
example : ¬ PTyped D0 NCtx.empty noObl Ctx.empty (.ex z int .nil) := by
  intro h
  cases h with
  | ex _ h =>
    cases h with
    | nil ho => exact absurd (ho z (Or.inr rfl)) (by decide)

example : Typed D0 noObl Ctx.empty NCtx.empty PCtx.empty (.ex z int .nil) :=
  .ex rfl rfl typed_nil

end R14

/-! ### R17. Lemma 4(iv): outputs may be ground before return, and before the call

`proc q : −int`, `q(y) :- (y = 7) . src(z) . 0`, `src ∈ Ext`; the calls
`q(x) . P` and `q(7) . P`. -/
namespace R17

def x : Var := 0
def Γ : Ctx := Ctx.empty.ext x int .u
/-- a continuation that needs the output ground -/
def P : Proc := .act (.send (.name out) (.var x)) .nil

/-- `q(x) . P` is typed … -/
example : Typed D0 noObl Γ Δ₀ PCtx.empty (.act (.call (.plain "q") [.tm (.var x)]) P) := by
  refine .call (sig := [.val .out int]) (.plain rfl)
    (.val (.var (m := .u) (by decide)) (fun h => by cases h) .nil)
    (by simp [pCaps]) (by simp [pCaps]) ?_
  refine .send (τ := int) (.chan (by decide)) (gr_name _ _) (.var (m := .g) (by decide))
    (gr_var (by decide)) ?_
  exact .nil (fun _ h => h.elim) (fun w => by simp [PCtx.eraseL])

example : expand [y₀] qBody [.tm (.var x)] P =
    .act (.unify (.var x) (lit 7)) (.act (.recv (.name src) z₀) P) := rfl

/-- … and so is its expansion, under the same `O`, `Γ` and `Δ`. After one
step of the body the output is `7`, before any return, in an execution that
may never return. -/
example : Typed D0 noObl Γ Δ₀ PCtx.empty (expand [y₀] qBody [.tm (.var x)] P) := by
  refine .unify (τ := int) (.var (m := .u) (by decide)) (.const (by constructor)) ?_
  refine .recv (τ := int) (.chan (by decide)) (gr_name _ _) (by decide) rfl (fun _ _ h => by cases h) ?_
  refine .send (τ := int) (.chan (by decide)) (gr_name _ _) (.var (m := .g) (by decide))
    (gr_var (by decide)) typed_nil

/-- `q(7) . 0`: the output actual is ground before R-PROC; a `−` position
accepts any term of its type. -/
example : Typed D0 noObl Γ Δ₀ PCtx.empty (.act (.call (.plain "q") [.tm (lit 7)]) .nil) := by
  refine .call (sig := [.val .out int]) (.plain rfl)
    (.val (.const (by constructor)) (fun h => by cases h) .nil) (by simp [pCaps]) (by simp [pCaps]) ?_
  exact .nil (fun _ h => h.elim) (fun w => by simp [PCtx.eraseL])

example : expand [y₀] qBody [.tm (lit 7)] .nil =
    .act (.unify (lit 7) (lit 7)) (.act (.recv (.name src) z₀) .nil) := rfl

example : Typed D0 noObl Γ Δ₀ PCtx.empty (expand [y₀] qBody [.tm (lit 7)] .nil) := by
  refine .unify (τ := int) (.const (by constructor)) (.const (by constructor)) ?_
  refine .recv (τ := int) (.chan (by decide)) (gr_name _ _) (by decide) rfl (fun _ _ h => by cases h) typed_nil

end R17

/-! ### R18. Lemma 4(iv): the world premise is sufficient, not necessary

`proc skip : +int`, `skip(n) :- 0`; `proc emit : +int`,
`emit(n) :- out⟨n⟩ . 0`; `Ext: out : ch(int)`; the empty `Δ`. -/
namespace R18

/-- `skip(1) . 0` and its expansion `0` are both typed under the empty `Δ`,
which does not extend `Δ₀`. -/
example : Typed D0 noObl Ctx.empty NCtx.empty PCtx.empty
    (.act (.call (.plain "skip") [.tm (lit 1)]) .nil) := by
  refine .call (sig := [.val .inp int]) (.plain rfl)
    (.val (.const (by constructor)) (fun _ => gr_const _ _) .nil) (by simp [pCaps]) (by simp [pCaps]) ?_
  exact .nil (fun _ h => h.elim) (fun w => by simp [PCtx.eraseL])

example : expand [n₀] skipBody [.tm (lit 1)] .nil = .nil := rfl

example : Typed D0 noObl Ctx.empty NCtx.empty PCtx.empty
    (expand [n₀] skipBody [.tm (lit 1)] .nil) := typed_nil

/-- `emit(1) . 0` is typed under the empty `Δ` as well: (proc) needs only the
signature and the argument … -/
example : Typed D0 noObl Ctx.empty NCtx.empty PCtx.empty
    (.act (.call (.plain "emit") [.tm (lit 1)]) .nil) := by
  refine .call (sig := [.val .inp int]) (.plain rfl)
    (.val (.const (by constructor)) (fun _ => gr_const _ _) .nil) (by simp [pCaps]) (by simp [pCaps]) ?_
  exact .nil (fun _ h => h.elim) (fun w => by simp [PCtx.eraseL])

example : expand [n₀] emitBody [.tm (lit 1)] .nil = .act (.send (.name out) (lit 1)) .nil := rfl

/-- … but its expansion is not: the body mentions `out`. So the world premise
cannot be dropped, and (iv) is not an equivalence. -/
example : ¬ Typed D0 noObl Ctx.empty NCtx.empty PCtx.empty
    (expand [n₀] emitBody [.tm (lit 1)] .nil) := by
  intro h
  cases h with
  | send hk _ _ _ _ => cases hk with | chan hc => cases hc

/-- Under a world the expansion is typed. -/
example : Typed D0 noObl Ctx.empty Δ₀ PCtx.empty (expand [n₀] emitBody [.tm (lit 1)] .nil) :=
  .send (τ := int) (.chan (by decide)) (gr_name _ _) (.const (by constructor)) (gr_const _ _) typed_nil

end R18

/-! ### R22. Lemma 2(i): injectivity on the whole of `dom Π`

`Π = {u : prom(int), φ! : prom(int)}`, `B = (u := 0) . (φ! := 1) . 0`,
`ρ = [u ↦ φ!]`. -/
namespace R22

def u : Var := 0
def φ : Name := 0
def Pi : PCtx := (PCtx.empty.ins (.pvar u) int).ins (.fut φ) int
def ρ : CapSubst := fun y => if y = u then some (.fut φ) else none
def B : Proc := .act (.bind (.pvar u) (lit 0)) (.act (.bind (.fut φ) (lit 1)) .nil)

example : Typed D0 noObl Ctx.empty NCtx.empty Pi B := by
  refine .bind (τ := int) (by decide) (.const (by constructor)) (gr_const _ _) ?_
  refine .bind (τ := int) (by decide) (.const (by constructor)) (gr_const _ _) ?_
  exact .nil (fun _ h => h.elim) (fun w => by
    by_cases h1 : w = .fut φ <;> by_cases h2 : w = .pvar u <;>
      simp [PCtx.erase, Pi, PCtx.ins, h1, h2])

/-- `ρ` is injective on the promise variables of `dom Π` … -/
example : ρ.InjOnPVars Pi := by
  intro y₁ y₂ h₁ h₂ _
  have e₁ : y₁ = u := by
    by_cases h : y₁ = u
    · exact h
    · exact absurd (by simp [Pi, PCtx.ins, h]) h₁
  have e₂ : y₂ = u := by
    by_cases h : y₂ = u
    · exact h
    · exact absurd (by simp [Pi, PCtx.ins, h]) h₂
  rw [e₁, e₂]

/-- Correct: … and still not a capability substitution for `Π` in the sense
of the lemma: it is not injective on the whole of `dom Π`. -/
example : ¬ CapSubstFor ρ Pi Ctx.empty := fun h => by
  have := h.inj (.pvar u) (.fut φ) (by decide) (by decide) rfl
  cases this

example : B.csubst ρ = .act (.bind (.fut φ) (lit 0)) (.act (.bind (.fut φ) (lit 1)) .nil) := rfl

/-- Wrong: accepting it. `Πρ` collapses to one entry and `Bρ` binds `φ`
twice; no linear context types it. -/
example : ¬ ∃ Pi' : PCtx, Typed D0 noObl Ctx.empty NCtx.empty Pi' (B.csubst ρ) := by
  rintro ⟨Pi', h⟩
  cases h with
  | bind _ _ _ h =>
    cases h with
    | bind h2 _ _ _ =>
      change (Pi'.erase (Cap.fut φ)) (Cap.fut φ) = some _ at h2
      rw [PCtx.erase_same] at h2
      cases h2

end R22

end StreamLog
