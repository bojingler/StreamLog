/-
StreamLog v0.9, §2: static semantics.

Contexts are finite maps in the spec. Here they are partial functions, which
makes context equalities extensional; finiteness is a separate predicate
(`Ctx.Finite`) and is assumed exactly where a fresh variable has to exist.

The typing rules are the rules of §2.2–§2.5 and nothing else. The
well-formedness conditions that §2.1 attaches to *judgments* (obligations in
scope, value variables and promise variables disjoint) are the predicate
`WF`; they are not consequences of the rules (see `Regression.lean`, R6 and
R9) and appear as hypotheses or conclusions of the lemmas that need them.
-/
import StreamLog.Syntax

namespace StreamLog

/-- Groundness modes: `ᵍ` known ground, `ᵘ` possibly unbound. -/
inductive Mode where
  | g | u
  deriving DecidableEq, Repr

/-- `Γ`: value variables with type and mode. -/
abbrev Ctx := Var → Option (Ty × Mode)
/-- `Δ`: names with their type `ch(τ)` or `fut(τ)`. -/
abbrev NCtx := Name → Option Ty
/-- `Π`: write capabilities with their payload type (linear). -/
abbrev PCtx := Cap → Option Ty
/-- Sets of variables (obligations `O`). -/
abbrev VSet := Var → Prop

namespace Ctx

def empty : Ctx := fun _ => none

/-- `Γ, x:τᵐ`. -/
def ext (Γ : Ctx) (x : Var) (τ : Ty) (m : Mode) : Ctx :=
  fun y => if y = x then some (τ, m) else Γ y

/-- `x` is known ground in `Γ`. -/
def isG (Γ : Ctx) (x : Var) : Bool :=
  match Γ x with
  | some (_, .g) => true
  | _ => false

/-- `gr_Γ(t)`: every variable of `t` is `ᵍ` in `Γ`. -/
def gr (Γ : Ctx) (t : Term) : Prop := ∀ x, x ∈ t.vars → Γ.isG x = true

def grB (Γ : Ctx) (t : Term) : Bool := t.vars.all Γ.isG

/-- `Γ ⊕ g(…)`: mark the listed variables ground. -/
def mark (Γ : Ctx) (xs : List Var) : Ctx :=
  fun x => match Γ x with
    | some (τ, m) => some (τ, if x ∈ xs then .g else m)
    | none => none

/-- `Γ ⊕ [t₁ = t₂]`: `Γ ⊕ g(t₁, t₂)` if one side is ground, `Γ` otherwise. -/
def markEq (Γ : Ctx) (t₁ t₂ : Term) : Ctx :=
  if Γ.grB t₁ || Γ.grB t₂ then Γ.mark (t₁.vars ++ t₂.vars) else Γ

/-- Contexts of the specification are finite. -/
def Finite (Γ : Ctx) : Prop := ∃ l : List Var, ∀ x, Γ x ≠ none → x ∈ l

/-- A context that assigns only `ᵘ` modes. -/
def AllU (Γ : Ctx) : Prop := ∀ x τ m, Γ x = some (τ, m) → m = .u

end Ctx

namespace NCtx
def empty : NCtx := fun _ => none
def ext (Δ : NCtx) (n : Name) (τ : Ty) : NCtx := fun k => if k = n then some τ else Δ k
end NCtx

namespace PCtx
def empty : PCtx := fun _ => none
def ins (Pi : PCtx) (w : Cap) (τ : Ty) : PCtx := fun v => if v = w then some τ else Pi v
def erase (Pi : PCtx) (w : Cap) : PCtx := fun v => if v = w then none else Pi v
def eraseL (Pi : PCtx) (ws : List Cap) : PCtx := fun v => if v ∈ ws then none else Pi v
/-- `Π = Π₁, Π₂` (disjoint union). -/
def Split (Pi Pi₁ Pi₂ : PCtx) : Prop :=
  ∀ w, (Pi₁ w = none ∧ Pi₂ w = Pi w) ∨ (Pi₂ w = none ∧ Pi₁ w = Pi w)
/-- `pv(Π)`: the promise variables of `dom Π`. -/
def pv (Pi : PCtx) : VSet := fun y => Pi (.pvar y) ≠ none
end PCtx

/-! ### Declarations -/

inductive IO where
  | inp | out
  deriving DecidableEq, Repr

/-- Parameter types `ρ ::= τ | prom(τ)` with the mode of value parameters. -/
inductive ParamTy where
  | val (m : IO) (τ : Ty)
  | prom (τ : Ty)
  deriving Repr

/-! ### Signature schemas of built-ins (§1.8) -/

/-- The types of a signature schema: value types that may contain type
variables `α` (numbered). -/
inductive STy where
  | tvar (α : Nat)
  | base (b : BaseTy)
  | data (d : Sym)
  | ch (σ : STy)
  | fut (σ : STy)
  | set (σ : STy)
  deriving DecidableEq, Repr

/-- Replace every type variable `α` by `s α`, the same type for every
occurrence of the same variable. -/
def STy.inst (s : Nat → Ty) : STy → Ty
  | .tvar α => s α
  | .base b => .base b
  | .data d => .data d
  | .ch σ => .ch (σ.inst s)
  | .fut σ => .fut (σ.inst s)
  | .set σ => .set (σ.inst s)

/-- A signature schema `b : m₁τ₁ × … × mₙτₙ`. -/
abbrev Schema := List (IO × STy)

/-- The modes `m₁ … mₙ` of a schema; they are the modes of every instance. -/
def Schema.modes (sch : Schema) : List IO := sch.map Prod.fst

/-- The signature obtained from a schema by the substitution `s` of types for
type variables. -/
def Schema.inst (sch : Schema) (s : Nat → Ty) : List (IO × Ty) :=
  sch.map (fun e => (e.1, e.2.inst s))

/-- The entries of `as` at the positions whose mode in `ms` is `m`: for a call
`p(ū)` against modes `m̄`, `pick .inp m̄ ū = in(ū)` and `pick .out m̄ ū = out(ū)`
(§2.1, Notation). -/
def pick {α : Type} (m : IO) : List IO → List α → List α
  | m' :: ms, a :: as => if m' = m then a :: pick m ms as else pick m ms as
  | _, _ => []

/-- The part of a program `⟨D, Cls, Tab, P₀⟩` that the static judgments use.
GPU eligibility (§3.6) is a property of the pure clauses; the static rules
only consult it, so it is abstract here.

The table of built-ins (§1.8) is not part of a program; it is fixed by the
specification. The mechanization takes it as a parameter, so that every
result holds for every table that satisfies (B1)–(B4) (`BuiltinsOk`,
`ConfigTyping.lean`): `builtinSig` gives the schemas, `Program.interp` and
`Program.completions` the interpretations. -/
structure Decls where
  /-- nullary constructor `a` ↦ its data type -/
  constOf : Sym → Option Sym
  /-- `g : τ₁ × … × τₙ → δ` -/
  conSig : Sym → Option (List Ty × Sym)
  /-- signatures of `pred` and `table` symbols -/
  predSig : Sym → Option (List (IO × Ty))
  /-- signatures of procedures -/
  procSig : Sym → Option (List ParamTy)
  gpuEligible : Sym → Prop
  /-- `Δ₀`, the typing of the environment channels `Ext` -/
  ext : NCtx
  /-- the single clause `q(ȳ) :- B` of a procedure -/
  procClause : Sym → Option (List Var × Proc)
  /-- the signature schema of each built-in of the table; `none` for a symbol
  that is not in the table (a call of it is ill-typed, §1.8, §2.3) -/
  builtinSig : Sym → Option Schema

/-- Each constant has one type: literals their base type, a nullary
constructor its data type. -/
def Decls.constTy (D : Decls) : Const → Option Ty
  | .int _ => some (.base .int)
  | .str _ => some (.base .string)
  | .sym a => (D.constOf a).map Ty.data

/-- `τ` is not name-free: `ch(·)` or `fut(·)` occurs in it, or in the
constructor signatures of a data type reachable from it (§1.2, "External
types"). Least fixpoint: the occurrence is reached along a finite path. -/
inductive Ty.HasNames (D : Decls) : Ty → Prop where
  | ch {τ : Ty} : Ty.HasNames D (.ch τ)
  | fut {τ : Ty} : Ty.HasNames D (.fut τ)
  | set {τ : Ty} : Ty.HasNames D τ → Ty.HasNames D (.set τ)
  | data {δ g : Sym} {τs : List Ty} {τ : Ty} :
      D.conSig g = some (τs, δ) → τ ∈ τs → Ty.HasNames D τ → Ty.HasNames D (.data δ)

/-- A **name-free** value type (§1.2). -/
def Ty.NameFree (D : Decls) (τ : Ty) : Prop := ¬ τ.HasNames D

/-- `sig` is an **instance** of the schema `sch` (§1.8): every type variable
is replaced by a name-free type, the same type for every occurrence of the
same variable. -/
def IsInstance (D : Decls) (sch : Schema) (sig : List (IO × Ty)) : Prop :=
  ∃ s : Nat → Ty, (∀ α, (s α).NameFree D) ∧ sig = sch.inst s

/-- `p` has the signature `sig`: declared with it by `pred` or `table`, or a
built-in of which `sig` is an instance of the schema (§2.3, (query)). -/
def HasPredSig (D : Decls) : PredSym → List (IO × Ty) → Prop
  | .builtin b, sig => ∃ sch, D.builtinSig b = some sch ∧ IsInstance D sch sig
  | .user p, sig => D.predSig p = some sig

/-- A built-in is not GPU-eligible: eligibility (§3.6, item 1) asks for a
table or a predicate declared all-output. -/
def GpuEligible (D : Decls) : PredSym → Prop
  | .builtin _ => False
  | .user p => D.gpuEligible p

/-! ### §2.2 Term typing `Γ;Δ ⊢ t : τ` -/

inductive HasTy (D : Decls) (Δ : NCtx) : Ctx → Term → Ty → Prop where
  | var {Γ : Ctx} {x : Var} {τ : Ty} {m : Mode} :
      Γ x = some (τ, m) → HasTy D Δ Γ (.var x) τ
  | const {Γ : Ctx} {a : Const} {τ : Ty} :
      D.constTy a = some τ → HasTy D Δ Γ (.const a) τ
  | con {Γ : Ctx} {g : Sym} {args : List Term} {τs : List Ty} {δ : Sym} :
      D.conSig g = some (τs, δ) → args.length = τs.length →
      (∀ p, p ∈ args.zip τs → HasTy D Δ Γ p.1 p.2) →
      HasTy D Δ Γ (.con g args) (.data δ)
  | chan {Γ : Ctx} {c : Name} {τ : Ty} :
      Δ c = some (.ch τ) → HasTy D Δ Γ (.name c) (.ch τ)
  | fut {Γ : Ctx} {φ : Name} {τ : Ty} :
      Δ φ = some (.fut τ) → HasTy D Δ Γ (.name φ) (.fut τ)
  | set {Γ : Ctx} {vs : List Term} {τ : Ty} :
      (∀ v, v ∈ vs → HasTy D Δ Ctx.empty v τ) → HasTy D Δ Γ (.setv vs) (.set τ)

/-! ### §2.3 Query checking `Γ;Δ ⊢q p(ū) ⇒ Γ₁` -/

/-- Arguments against a signature `m̄τ̄`: well-typed, inputs ground. -/
inductive QArgs (D : Decls) (Δ : NCtx) (Γ : Ctx) : List (IO × Ty) → List Term → Prop where
  | nil : QArgs D Δ Γ [] []
  | cons {m : IO} {τ : Ty} {sig : List (IO × Ty)} {u : Term} {ū : List Term} :
      HasTy D Δ Γ u τ → (m = .inp → Γ.gr u) → QArgs D Δ Γ sig ū →
      QArgs D Δ Γ ((m, τ) :: sig) (u :: ū)

/-- `out(ū)`: the terms at the `−` positions. -/
def qOuts : List (IO × Ty) → List Term → List Term
  | (.out, _) :: sig, u :: ū => u :: qOuts sig ū
  | (.inp, _) :: sig, _ :: ū => qOuts sig ū
  | _, _ => []

/-- (query). `Γ₁ = Γ ⊕ g(out(ū))`. -/
def Query (D : Decls) (Δ : NCtx) (Γ : Ctx) (p : PredSym) (ū : List Term) (Γ₁ : Ctx) : Prop :=
  ∃ sig, HasPredSig D p sig ∧ QArgs D Δ Γ sig ū ∧ Γ₁ = Γ.mark (Term.varsL (qOuts sig ū))

/-! ### §2.4 Pure goal typing `O;Γ;Δ ⊢ₚ G` -/

inductive PTyped (D : Decls) (Δ : NCtx) : VSet → Ctx → Goal → Prop where
  | nil {O : VSet} {Γ : Ctx} :
      (∀ x, O x → Γ.isG x = true) → PTyped D Δ O Γ .nil
  | unify {O : VSet} {Γ : Ctx} {t₁ t₂ : Term} {τ : Ty} {G : Goal} :
      HasTy D Δ Γ t₁ τ → HasTy D Δ Γ t₂ τ → PTyped D Δ O (Γ.markEq t₁ t₂) G →
      PTyped D Δ O Γ (.unify t₁ t₂ G)
  | call {O : VSet} {Γ Γ₁ : Ctx} {p : PredSym} {ū : List Term} {G : Goal} :
      Query D Δ Γ p ū Γ₁ → PTyped D Δ O Γ₁ G → PTyped D Δ O Γ (.call p ū G)
  | ex {O : VSet} {Γ : Ctx} {x : Var} {τ : Ty} {G : Goal} :
      Γ x = none → PTyped D Δ (fun y => O y ∨ y = x) (Γ.ext x τ .u) G →
      PTyped D Δ O Γ (.ex x τ G)

/-! ### §2.5 Process typing `O;Γ;Δ;Π ⊢ P` -/

/-- Actuals against a procedure signature: a term at a value position (typed,
ground if the mode is `+`), a capability at a promise position. -/
inductive PArgs (D : Decls) (Δ : NCtx) (Γ : Ctx) : List ParamTy → List Actual → Prop where
  | nil : PArgs D Δ Γ [] []
  | val {m : IO} {τ : Ty} {sig : List ParamTy} {t : Term} {es : List Actual} :
      HasTy D Δ Γ t τ → (m = .inp → Γ.gr t) → PArgs D Δ Γ sig es →
      PArgs D Δ Γ (.val m τ :: sig) (.tm t :: es)
  | prom {τ : Ty} {sig : List ParamTy} {w : Cap} {es : List Actual} :
      PArgs D Δ Γ sig es → PArgs D Δ Γ (.prom τ :: sig) (.cap w :: es)

/-- `out(ē)`: the terms at the `−` value positions. -/
def pOuts : List ParamTy → List Actual → List Term
  | .val .out _ :: sig, .tm t :: es => t :: pOuts sig es
  | _ :: sig, _ :: es => pOuts sig es
  | _, _ => []

/-- `Π_args` as a list: the capabilities at the promise positions, each with
the payload type of its parameter. -/
def pCaps : List ParamTy → List Actual → List (Cap × Ty)
  | .prom τ :: sig, .cap w :: es => (w, τ) :: pCaps sig es
  | _ :: sig, _ :: es => pCaps sig es
  | _, _ => []

/-- All value positions of a signature have mode `+` (premise of (spawn)). -/
def AllInputs (sig : List ParamTy) : Prop := ∀ m τ, ParamTy.val m τ ∈ sig → m = .inp

inductive Typed (D : Decls) (O : VSet) : Ctx → NCtx → PCtx → Proc → Prop where
  | nil {Γ : Ctx} {Δ : NCtx} {Pi : PCtx} :
      (∀ x, O x → Γ.isG x = true) → (∀ w, Pi w = none) → Typed D O Γ Δ Pi .nil
  | send {Γ : Ctx} {Δ : NCtx} {Pi : PCtx} {k t : Term} {τ : Ty} {P : Proc} :
      HasTy D Δ Γ k (.ch τ) → Γ.gr k → HasTy D Δ Γ t τ → Γ.gr t →
      Typed D O Γ Δ Pi P → Typed D O Γ Δ Pi (.act (.send k t) P)
  | recv {Γ : Ctx} {Δ : NCtx} {Pi : PCtx} {k : Term} {x : Var} {τ : Ty} {P : Proc} :
      HasTy D Δ Γ k (.ch τ) → Γ.gr k → Γ x = none → Pi (.pvar x) = none →
      Typed D O (Γ.ext x τ .g) Δ Pi P → Typed D O Γ Δ Pi (.act (.recv k x) P)
  | unify {Γ : Ctx} {Δ : NCtx} {Pi : PCtx} {t₁ t₂ : Term} {τ : Ty} {P : Proc} :
      HasTy D Δ Γ t₁ τ → HasTy D Δ Γ t₂ τ →
      Typed D O (Γ.markEq t₁ t₂) Δ Pi P → Typed D O Γ Δ Pi (.act (.unify t₁ t₂) P)
  | bind {Γ : Ctx} {Δ : NCtx} {Pi : PCtx} {w : Cap} {t : Term} {τ : Ty} {P : Proc} :
      Pi w = some τ → HasTy D Δ Γ t τ → Γ.gr t →
      Typed D O Γ Δ (Pi.erase w) P → Typed D O Γ Δ Pi (.act (.bind w t) P)
  | wait {Γ : Ctx} {Δ : NCtx} {Pi : PCtx} {k : Term} {x : Var} {τ : Ty} {P : Proc} :
      HasTy D Δ Γ k (.fut τ) → Γ.gr k → Γ x = none → Pi (.pvar x) = none →
      Typed D O (Γ.ext x τ .g) Δ Pi P → Typed D O Γ Δ Pi (.act (.wait k x) P)
  | call {Γ : Ctx} {Δ : NCtx} {Pi : PCtx} {q : Sym} {sig : List ParamTy}
      {es : List Actual} {P : Proc} :
      D.procSig q = some sig → PArgs D Δ Γ sig es →
      ((pCaps sig es).map Prod.fst).Nodup →
      (∀ w τ, (w, τ) ∈ pCaps sig es → Pi w = some τ) →
      Typed D O (Γ.mark (Term.varsL (pOuts sig es))) Δ
        (Pi.eraseL ((pCaps sig es).map Prod.fst)) P →
      Typed D O Γ Δ Pi (.act (.call q es) P)
  | spawn {Γ : Ctx} {Δ : NCtx} {Pi : PCtx} {q : Sym} {sig : List ParamTy}
      {es : List Actual} {P : Proc} :
      D.procSig q = some sig → AllInputs sig → PArgs D Δ Γ sig es →
      ((pCaps sig es).map Prod.fst).Nodup →
      (∀ w τ, (w, τ) ∈ pCaps sig es → Pi w = some τ) →
      Typed D O Γ Δ (Pi.eraseL ((pCaps sig es).map Prod.fst)) P →
      Typed D O Γ Δ Pi (.act (.spawn q es) P)
  | once {Γ Γ₁ : Ctx} {Δ : NCtx} {Pi : PCtx} {p : PredSym} {ū : List Term} {P : Proc} :
      Query D Δ Γ p ū Γ₁ → Typed D O Γ₁ Δ Pi P → Typed D O Γ Δ Pi (.act (.once p ū) P)
  | ite {Γ Γ₁ : Ctx} {Δ : NCtx} {Pi : PCtx} {p : PredSym} {ū : List Term} {P₁ P₂ : Proc} :
      Query D Δ Γ p ū Γ₁ → Typed D O Γ₁ Δ Pi P₁ → Typed D O Γ Δ Pi P₂ →
      Typed D O Γ Δ Pi (.ite p ū P₁ P₂)
  /-- (all) for `kd = dfs`, (gpu) for `tabled` and `gpu`. -/
  | all {Γ Γ₁ : Ctx} {Δ : NCtx} {Pi : PCtx} {kd : AllKind} {d t : Term} {τ : Ty}
      {p : PredSym} {ū : List Term} {P : Proc} :
      Query D Δ Γ p ū Γ₁ → HasTy D Δ Γ₁ t τ → Γ₁.gr t → HasTy D Δ Γ d (.set τ) →
      (kd ≠ .dfs → GpuEligible D p) →
      Typed D O (Γ.mark d.vars) Δ Pi P → Typed D O Γ Δ Pi (.act (.all kd d t p ū) P)
  | par {Γ : Ctx} {Δ : NCtx} {Pi Pi₁ Pi₂ : PCtx} {P Q : Proc} :
      Pi.Split Pi₁ Pi₂ → Typed D O Γ Δ Pi₁ P → Typed D O Γ Δ Pi₂ Q →
      Typed D O Γ Δ Pi (.par P Q)
  | newc {Γ : Ctx} {Δ : NCtx} {Pi : PCtx} {c : Name} {τ : Ty} {κ : Nat} {P : Proc} :
      Δ c = none → Typed D O Γ (Δ.ext c (.ch τ)) Pi P → Typed D O Γ Δ Pi (.newc c τ κ P)
  | newf {Γ : Ctx} {Δ : NCtx} {Pi : PCtx} {φ : Name} {τ : Ty} {P : Proc} :
      Δ φ = none → Pi (.fut φ) = none →
      Typed D O Γ (Δ.ext φ (.fut τ)) (Pi.ins (.fut φ) τ) P → Typed D O Γ Δ Pi (.newf φ τ P)
  | ex {Γ : Ctx} {Δ : NCtx} {Pi : PCtx} {x : Var} {τ : Ty} {P : Proc} :
      Γ x = none → Pi (.pvar x) = none →
      Typed D O (Γ.ext x τ .u) Δ Pi P → Typed D O Γ Δ Pi (.ex x τ P)

/-- Well-formedness of a judgment `O;Γ;Δ;Π ⊢ P` (§2.1): obligations are in
scope, and every variable in scope is in exactly one of `Γ` and `pv(Π)`. -/
structure WF (O : VSet) (Γ : Ctx) (Pi : PCtx) : Prop where
  obl : ∀ x, O x → Γ x ≠ none
  mixed : ∀ x, Γ x ≠ none → Pi (.pvar x) = none

/-! ### Clauses (§2.4, §2.5 remarks) -/

/-- `Γ₀` of a clause head: `+` parameters ground, `−` parameters unbound. -/
def paramCtx : List ParamTy → List Var → Ctx
  | .val m τ :: sig, y :: ys => (paramCtx sig ys).ext y τ (if m = .inp then .g else .u)
  | .prom _ :: sig, _ :: ys => paramCtx sig ys
  | _, _ => Ctx.empty

/-- `O` of a clause head: the `−` parameters. -/
def paramObl : List ParamTy → List Var → VSet
  | .val .out _ :: sig, y :: ys => fun x => x = y ∨ paramObl sig ys x
  | _ :: sig, _ :: ys => paramObl sig ys
  | _, _ => fun _ => False

/-- `Π₀` of a clause head: the promise parameters. -/
def paramProm : List ParamTy → List Var → PCtx
  | .prom τ :: sig, y :: ys => (paramProm sig ys).ins (.pvar y) τ
  | _ :: sig, _ :: ys => paramProm sig ys
  | _, _ => PCtx.empty

/-- A procedure clause `q(ȳ) :- B` is well-typed: linear head, sequential
body, `O;Γ₀;Δ₀;Π₀ ⊢ B`. -/
structure ProcClauseOk (D : Decls) (sig : List ParamTy) (ys : List Var) (B : Proc) : Prop where
  arity : ys.length = sig.length
  linear : ys.Nodup
  seq : B.Seq
  typed : Typed D (paramObl sig ys) (paramCtx sig ys) D.ext (paramProm sig ys) B

/-- The value part of the parameter substitution `[ȳ ↦ ē]`. -/
def paramSubst : List Var → List Actual → Subst
  | y :: ys, .tm t :: es => (paramSubst ys es).upd y t
  | _ :: ys, _ :: es => paramSubst ys es
  | _, _ => Subst.empty

/-- The capability part of `[ȳ ↦ ē]`. -/
def paramCSubst : List Var → List Actual → CapSubst
  | y :: ys, .cap w :: es => fun z => if z = y then some w else paramCSubst ys es z
  | _ :: ys, _ :: es => paramCSubst ys es
  | _, _ => fun _ => none

/-- The right-hand side of R-PROC, `(B ▹ P)[ȳ ↦ ē]`, for a clause variant
`q(ȳ) :- B` that is already fresh. -/
def expand (ys : List Var) (B : Proc) (es : List Actual) (P : Proc) : Proc :=
  ((B ▹ P).subst (paramSubst ys es)).csubst (paramCSubst ys es)

end StreamLog
