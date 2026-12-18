/-
StreamLog v0.10.1, §2: static semantics.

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
/-- `Π, w₁:prom(σ₁), …` (v0.13: the capabilities a receive binds). -/
def insL (Pi : PCtx) : List (Cap × Ty) → PCtx
  | [] => Pi
  | (w, τ) :: ws => (insL Pi ws).ins w τ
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

/-- `ρσ`: the instance substitution applied to the type of a parameter; modes
are not affected (§1.9). -/
def ParamTy.isubst (σ : Inst) : ParamTy → ParamTy
  | .val m τ => .val m (τ.isubst σ)
  | .prom τ => .prom (τ.isubst σ)

/-! ### Signatures and their instances (§1.8, §1.9)

A signature schema of a built-in and the signature of a declared predicate
are both lists of modes and types that may contain type parameters. Since
v0.10 the parameters of a schema are name-free parameters `⋄α`, instantiated
like those of a declared signature, so one type language serves both. -/

/-- A signature schema `b : m₁τ₁ × … × mₙτₙ`. -/
abbrev Schema := List (IO × Ty)

/-- The modes `m₁ … mₙ` of a schema; they are the modes of every instance. -/
def Schema.modes (sch : Schema) : List IO := sch.map Prod.fst

/-- The instance `m̄τ̄σ` of a signature or schema: `σ` applied to every type,
the modes unchanged. -/
def Schema.inst (sch : Schema) (σ : Inst) : Schema :=
  sch.map (fun e => (e.1, e.2.isubst σ))

/-- The entries of `as` at the positions whose mode in `ms` is `m`: for a call
`p(ū)` against modes `m̄`, `pick .inp m̄ ū = in(ū)` and `pick .out m̄ ū = out(ū)`
(§2.1, Notation). -/
def pick {α : Type} (m : IO) : List IO → List α → List α
  | m' :: ms, a :: as => if m' = m then a :: pick m ms as else pick m ms as
  | _, _ => []

/-- The part of a program `⟨D, Cls, Tab, P₀⟩` that the static judgments use.
GPU eligibility (§3.6) is a property of the pure clauses; the static rules
only consult it, so it is abstract here.

The types of `conSig`, `predSig` and `procSig` may contain type parameters
(§1.9). `dataParams δ` lists the parameters `π̄` of `data δ(π̄) = …`; the
constructors and constants of `δ` have the signatures `g : τ̄ → δ(π̄)` and
`a : δ(π̄)`. That the only parameters in the `τ̄` are those in `π̄` is the
well-formedness condition `Decls.DataWF`, assumed where it is needed
(Lemma 10, `Program.Ok`). The prelude of §1.9 is a set of declarations like
any other; nothing in the development depends on which data types exist.

The table of built-ins (§1.8) is not part of a program; it is fixed by the
specification. The mechanization takes it as a parameter, so that every
result holds for every table that satisfies (B1)–(B4) (`BuiltinsOk`,
`ConfigTyping.lean`): `builtinSig` gives the schemas, `Program.interp` and
`Program.completions` the interpretations. -/
structure Decls where
  /-- the type parameters `π̄` of `data δ(π̄) = …` -/
  dataParams : Sym → Option (List TParam)
  /-- nullary constructor `a` ↦ its data type -/
  constOf : Sym → Option Sym
  /-- `g : τ₁ × … × τₙ → δ(π̄)`, with the parameters `π̄` of `δ` -/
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

/-- The instance substitution of a data instance `δ(τ̄)`: the parameters `π̄`
of the declaration of `δ` mapped to `τ̄`, position by position (the first
occurrence of a parameter counts); every other parameter to itself. -/
def instOf : List TParam → List Ty → Inst
  | π' :: πs, τ :: τs => fun π => if π = π' then τ else instOf πs τs π
  | _, _ => Ty.param

/-- `τ` is not name-free: `ch(·)`, `fut(·)` or an unrestricted parameter `α`
occurs in it, or in the constructor argument types of an instance reachable
from it (§1.2, "Name-free and external types"). The constructor argument
types of `δ(τ̄)` are those of the declaration with `τ̄` put for its
parameters. Least fixpoint: the occurrence is reached along a finite path. -/
inductive Ty.HasNames (D : Decls) : Ty → Prop where
  | ch {τ : Ty} : Ty.HasNames D (.ch τ)
  | fut {τ : Ty} : Ty.HasNames D (.fut τ)
  | snd {τ : Ty} : Ty.HasNames D (.snd τ)
  | rcv {τ : Ty} : Ty.HasNames D (.rcv τ)
  | msg {τ : Ty} {σs : List Ty} : Ty.HasNames D (.msg τ σs)
  | param {π : TParam} : π.nf = false → Ty.HasNames D (.param π)
  | set {τ : Ty} : Ty.HasNames D τ → Ty.HasNames D (.set τ)
  | arg {δ : Sym} {targs : List Ty} {τ : Ty} :
      τ ∈ targs → Ty.HasNames D τ → Ty.HasNames D (.data δ targs)
  | data {δ g : Sym} {τs : List Ty} {πs : List TParam} {targs : List Ty} {τ : Ty} :
      D.conSig g = some (τs, δ) → D.dataParams δ = some πs → targs.length = πs.length →
      τ ∈ τs → Ty.HasNames D (τ.isubst (instOf πs targs)) → Ty.HasNames D (.data δ targs)

/-- A **name-free** value type (§1.2). A name-free parameter `⋄α` is
name-free, an unrestricted one is not. -/
def Ty.NameFree (D : Decls) (τ : Ty) : Prop := ¬ τ.HasNames D

/-- `σ` is an **instance substitution** (§1.9): it maps every name-free
parameter to a name-free type. -/
def InstSubst (D : Decls) (σ : Inst) : Prop := ∀ π : TParam, π.nf = true → (σ π).NameFree D

/-- `sig` is an **instance** of the schema or signature `sch` (§1.8, §1.9):
`sch` under an instance substitution. -/
def IsInstance (D : Decls) (sch : Schema) (sig : List (IO × Ty)) : Prop :=
  ∃ σ : Inst, InstSubst D σ ∧ sig = sch.inst σ

/-- `p` has the signature `sig` at the call: for a declared predicate (`pred`
or `table`), the instance of its signature at the instance recorded at the
call; for a built-in, any instance of its schema (§2.3, (query)). -/
def HasPredSig (D : Decls) : PredSym → List (IO × Ty) → Prop
  | .builtin b, sig => ∃ sch, D.builtinSig b = some sch ∧ IsInstance D sch sig
  | .user p, sig => ∃ sig₀, D.predSig p.sym = some sig₀ ∧ InstSubst D p.inst ∧
      sig = Schema.inst sig₀ p.inst

/-- The procedure `q` has the signature `sig` at the call: the instance of its
declared signature at the instance recorded at the call ((proc), (spawn)). -/
def Decls.HasProcSig (D : Decls) (q : Ref) (sig : List ParamTy) : Prop :=
  ∃ sig₀, D.procSig q.sym = some sig₀ ∧ InstSubst D q.inst ∧ sig = sig₀.map (ParamTy.isubst q.inst)

/-- A built-in is not GPU-eligible: eligibility (§3.6, item 1) asks for a
table or a predicate declared all-output. -/
def GpuEligible (D : Decls) : PredSym → Prop
  | .builtin _ => False
  | .user p => D.gpuEligible p.sym

/-- The types of a constant ((const), (lit)). An integer literal has the type
`int` and also `rat`; a non-integral rational (`den ≠ 1`, so that one value
has one term) the type `rat`; a string literal `string`; a constant of a data
type every instance `δ(π̄)σ` of its declaration. -/
inductive Decls.ConstTy (D : Decls) : Const → Ty → Prop where
  | int {n : Int} : D.ConstTy (.int n) (.base .int)
  | intRat {n : Int} : D.ConstTy (.int n) (.base .rat)
  | rat {q : Rat} : q.den ≠ 1 → D.ConstTy (.rat q) (.base .rat)
  | str {s : String} : D.ConstTy (.str s) (.base .string)
  | sym {a δ : Sym} {πs : List TParam} {targs : List Ty} :
      D.constOf a = some δ → D.dataParams δ = some πs → targs.length = πs.length →
      InstSubst D (instOf πs targs) → D.ConstTy (.sym a) (.data δ targs)

/-- The argument types `τs'` of the constructor `g` at the data instance
`δ(targs)`: `g : τ̄ → δ(π̄)` is declared, `σ = instOf π̄ targs` is an instance
substitution for the declaration, and `τs' = τ̄σ` ((con)). -/
def Decls.ConInst (D : Decls) (g : Sym) (τs' : List Ty) (δ : Sym) (targs : List Ty) : Prop :=
  ∃ τs πs, D.conSig g = some (τs, δ) ∧ D.dataParams δ = some πs ∧
    targs.length = πs.length ∧ InstSubst D (instOf πs targs) ∧
    τs' = τs.map (Ty.isubst (instOf πs targs))

/-! ### Well-formed declarations (§1.9) -/

/-- The only type parameters in the argument types of a constructor are the
parameters of its data declaration (§1.2, §1.9). -/
def Decls.DataWF (D : Decls) : Prop :=
  ∀ g τs δ πs, D.conSig g = some (τs, δ) → D.dataParams δ = some πs →
    ∀ τ, τ ∈ τs → ∀ π, π ∈ τ.params → π ∈ πs

/-- The payload types of `Ext` are closed (§1.9). -/
def Decls.ExtClosed (D : Decls) : Prop := ∀ c τ, D.ext c = some τ → τ.Closed

/-! ### §2.2 Term typing `Γ;Δ ⊢ t : τ` -/

/-- (var), (const) with (lit), (con), (chan), (fut), (set). The instance
substitution of (const) and (con) is determined by the type `δ(targs)` of the
term (`ConstTy`, `ConInst`). (asc) is absent: ascriptions are removed before
§3 and §4 (§1.3), and the term language here is that of the program with its
ascriptions removed. -/
inductive HasTy (D : Decls) (Δ : NCtx) : Ctx → Term → Ty → Prop where
  | var {Γ : Ctx} {x : Var} {τ : Ty} {m : Mode} :
      Γ x = some (τ, m) → HasTy D Δ Γ (.var x) τ
  | const {Γ : Ctx} {a : Const} {τ : Ty} :
      D.ConstTy a τ → HasTy D Δ Γ (.const a) τ
  | con {Γ : Ctx} {g : Sym} {args : List Term} {τs : List Ty} {δ : Sym} {targs : List Ty} :
      D.ConInst g τs δ targs → args.length = τs.length →
      (∀ p, p ∈ args.zip τs → HasTy D Δ Γ p.1 p.2) →
      HasTy D Δ Γ (.con g args) (.data δ targs)
  | chan {Γ : Ctx} {c : Name} {τ : Ty} :
      Δ c = some (.ch τ) → HasTy D Δ Γ (.name c) (.ch τ)
  | fut {Γ : Ctx} {φ : Name} {τ : Ty} :
      Δ φ = some (.fut τ) → HasTy D Δ Γ (.name φ) (.fut τ)
  /-- v0.13: a send end `c⁺`, a name of its own (§1.3). -/
  | sndEnd {Γ : Ctx} {c : Name} {τ : Ty} :
      Δ c = some (.snd τ) → HasTy D Δ Γ (.name c) (.snd τ)
  /-- v0.13: a receive end `c⁻`. -/
  | rcvEnd {Γ : Ctx} {c : Name} {τ : Ty} :
      Δ c = some (.rcv τ) → HasTy D Δ Γ (.name c) (.rcv τ)
  | set {Γ : Ctx} {vs : List Term} {τ : Ty} :
      (∀ v, v ∈ vs → HasTy D Δ Ctx.empty v τ) → τ.NameFree D →
      HasTy D Δ Γ (.setv vs) (.set τ)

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

/-- `res(agg, τ̄) = τ` (§2.4, v0.12): `int` for `count`; for `sum` the first type of the
tuple, if it is `int` or `rat`; for `min` and `max` the first type, if it is name-free. -/
inductive AggRes (D : Decls) : AggKind → List Ty → Ty → Prop where
  | count {τs : List Ty} : AggRes D .count τs (.base .int)
  | sumInt {τs : List Ty} : AggRes D .sum (.base .int :: τs) (.base .int)
  | sumRat {τs : List Ty} : AggRes D .sum (.base .rat :: τs) (.base .rat)
  | min {τ : Ty} {τs : List Ty} : τ.NameFree D → AggRes D .min (τ :: τs) τ
  | max {τ : Ty} {τs : List Ty} : τ.NameFree D → AggRes D .max (τ :: τs) τ

/-- `Γ, z̄:τ̄ᵘ`: the context extended by the tuple variables of an aggregate. -/
def Ctx.extL (Γ : Ctx) : List (Var × Ty) → Ctx
  | [] => Γ
  | z :: zs => (Γ.ext z.1 z.2 .u).extL zs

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
  /-- (p-not), v0.12: the call is checked as a query, every argument is ground, and the
  continuation is typed under `Γ`, not under the query's `Γ₁`. -/
  | neg {O : VSet} {Γ Γ₁ : Ctx} {p : PredSym} {ū : List Term} {G : Goal} :
      Query D Δ Γ p ū Γ₁ → (∀ u, u ∈ ū → Γ.gr u) → PTyped D Δ O Γ G →
      PTyped D Δ O Γ (.neg p ū G)
  /-- (p-agg), v0.12.1: the tuple variables are new (and pairwise distinct, §1.4), the atom
  is a query under the context extended by them and grounds each of them, its other
  variables are ground, the destination has the result type, and the continuation is typed
  under `Γ ⊕ g(t)`. -/
  | agg {O : VSet} {Γ Γ₁ : Ctx} {k : AggKind} {d : Term} {zs : List (Var × Ty)}
      {p : PredSym} {ū : List Term} {G : Goal} {τ : Ty} :
      (∀ z, z ∈ zs → Γ z.1 = none) → (zs.map Prod.fst).Nodup →
      Query D Δ (Γ.extL zs) p ū Γ₁ →
      (∀ x, x ∈ Term.varsL ū → x ∉ zs.map Prod.fst → Γ.isG x = true) →
      (∀ z, z ∈ zs → Γ₁.isG z.1 = true) →
      AggRes D k (zs.map Prod.snd) τ →
      HasTy D Δ Γ d τ →
      PTyped D Δ O (Γ.mark d.vars) G →
      PTyped D Δ O Γ (.agg k d zs p ū G)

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

/-- v0.13: the message type `τ ; prom(σ₁),…,prom(σₙ)` (§1.2); for `n = 0` it is
`τ` itself. -/
def Ty.msgOf (τ : Ty) : List Ty → Ty
  | [] => τ
  | σ :: σs => .msg τ (σ :: σs)

/-- `τ` is no message type: a payload is a value type (§1.2), so the decomposition of a
message type `τ ; prom(σ̄)` into payload and promises is unique. -/
def Ty.NotMsg (τ : Ty) : Prop := ∀ a b, τ ≠ .msg a b

/-- An instance substitution whose values are no message types (they are value types,
§1.9). -/
def Inst.NoMsg (σ : Inst) : Prop := ∀ π, (σ π).NotMsg

/-- v0.13: the prelude type `std::outcome` of the future that a group resolves. -/
def Ty.outcome : Ty := .data "std::outcome" []

inductive Typed (D : Decls) (O : VSet) : Ctx → NCtx → PCtx → Proc → Prop where
  | nil {Γ : Ctx} {Δ : NCtx} {Pi : PCtx} :
      (∀ x, O x → Γ.isG x = true) → (∀ w, Pi w = none) → Typed D O Γ Δ Pi .nil
  | send {Γ : Ctx} {Δ : NCtx} {Pi : PCtx} {k t : Term} {τ : Ty} {P : Proc} :
      HasTy D Δ Γ k (.ch τ) → Γ.gr k → HasTy D Δ Γ t τ → Γ.gr t →
      Typed D O Γ Δ Pi P → Typed D O Γ Δ Pi (.act (.send k t) P)
  | recv {Γ : Ctx} {Δ : NCtx} {Pi : PCtx} {k : Term} {x : Var} {τ : Ty} {P : Proc} :
      HasTy D Δ Γ k (.ch τ) → Γ.gr k → Γ x = none → Pi (.pvar x) = none →
      τ.NotMsg →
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
  | call {Γ : Ctx} {Δ : NCtx} {Pi : PCtx} {q : Ref} {sig : List ParamTy}
      {es : List Actual} {P : Proc} :
      D.HasProcSig q sig → PArgs D Δ Γ sig es →
      ((pCaps sig es).map Prod.fst).Nodup →
      (∀ w τ, (w, τ) ∈ pCaps sig es → Pi w = some τ) →
      Typed D O (Γ.mark (Term.varsL (pOuts sig es))) Δ
        (Pi.eraseL ((pCaps sig es).map Prod.fst)) P →
      Typed D O Γ Δ Pi (.act (.call q es) P)
  | spawn {Γ : Ctx} {Δ : NCtx} {Pi : PCtx} {q : Ref} {sig : List ParamTy}
      {es : List Actual} {P : Proc} :
      D.HasProcSig q sig → AllInputs sig → PArgs D Δ Γ sig es →
      ((pCaps sig es).map Prod.fst).Nodup →
      (∀ w τ, (w, τ) ∈ pCaps sig es → Pi w = some τ) →
      Typed D O Γ Δ (Pi.eraseL ((pCaps sig es).map Prod.fst)) P →
      Typed D O Γ Δ Pi (.act (.spawn q es) P)
  | once {Γ Γ₁ : Ctx} {Δ : NCtx} {Pi : PCtx} {p : PredSym} {ū : List Term} {P : Proc} :
      Query D Δ Γ p ū Γ₁ → Typed D O Γ₁ Δ Pi P → Typed D O Γ Δ Pi (.act (.once p ū) P)
  | ite {Γ Γ₁ : Ctx} {Δ : NCtx} {Pi : PCtx} {p : PredSym} {ū : List Term} {P₁ P₂ : Proc} :
      Query D Δ Γ p ū Γ₁ → Typed D O Γ₁ Δ Pi P₁ → Typed D O Γ Δ Pi P₂ →
      Typed D O Γ Δ Pi (.ite p ū P₁ P₂)
  /-- (all) for `kd = dfs`, (gpu) for `tabled` and `gpu`. The premise that
  the element type `τ` is name-free is not written in the rules of §2.5; in
  the specification it follows from `Γ;Δ ⊢ d : set(τ)`, because every type
  that occurs (written in a binder, §2.5, or in a declaration, §1.9) has
  name-free set elements. The mechanization does not model that
  well-formedness of types, and states its one consequence that the proofs
  use here (R-ALL-DONE, R-TAB-ALL, R-GPU-ALL type the collected set by
  (set)). -/
  | all {Γ Γ₁ : Ctx} {Δ : NCtx} {Pi : PCtx} {kd : AllKind} {d t : Term} {τ : Ty}
      {p : PredSym} {ū : List Term} {P : Proc} :
      Query D Δ Γ p ū Γ₁ → HasTy D Δ Γ₁ t τ → Γ₁.gr t → HasTy D Δ Γ d (.set τ) →
      τ.NameFree D → (kd ≠ .dfs → GpuEligible D p) →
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
  /-- v0.13 (send): on a channel or a send end; the capabilities `w̄` move into the
  message, so the continuation is typed without them. -/
  | sendc {Γ : Ctx} {Δ : NCtx} {Pi : PCtx} {k t : Term} {τ : Ty} {σs : List Ty}
      {ws : List Cap} {P : Proc} :
      (HasTy D Δ Γ k (.ch (τ.msgOf σs)) ∨ HasTy D Δ Γ k (.snd (τ.msgOf σs))) → Γ.gr k →
      HasTy D Δ Γ t τ → Γ.gr t →
      ws.Nodup → ws.length = σs.length →
      (∀ w σ, (w, σ) ∈ ws.zip σs → Pi w = some σ) →
      Typed D O Γ Δ (Pi.eraseL ws) P → Typed D O Γ Δ Pi (.act (.sendc k t ws) P)
  /-- v0.13 (recv): on a channel or a receive end; the binders `x` and `ȳ` are fresh
  for both contexts, and the capabilities of the message enter `Π` under `ȳ`. -/
  | recvc {Γ : Ctx} {Δ : NCtx} {Pi : PCtx} {k : Term} {x : Var} {ys : List Var} {τ : Ty}
      {σs : List Ty} {P : Proc} :
      (HasTy D Δ Γ k (.ch (τ.msgOf σs)) ∨ HasTy D Δ Γ k (.rcv (τ.msgOf σs))) → Γ.gr k →
      Γ x = none → Pi (.pvar x) = none →
      (∀ y, y ∈ ys → Γ y = none ∧ Pi (.pvar y) = none) → (x :: ys).Nodup →
      ys.length = σs.length → τ.NotMsg →
      Typed D O (Γ.ext x τ .g) Δ (Pi.insL ((ys.map Cap.pvar).zip σs)) P →
      Typed D O Γ Δ Pi (.recvc k x ys P)
  /-- v0.13 (on): as (recv) for the then-branch; the else-branch, at the end of the
  stream, is typed with `Γ` and `Π` alone. -/
  | on {Γ : Ctx} {Δ : NCtx} {Pi : PCtx} {k : Term} {x : Var} {ys : List Var} {τ : Ty}
      {σs : List Ty} {P Q : Proc} :
      (HasTy D Δ Γ k (.ch (τ.msgOf σs)) ∨ HasTy D Δ Γ k (.rcv (τ.msgOf σs))) → Γ.gr k →
      Γ x = none → Pi (.pvar x) = none →
      (∀ y, y ∈ ys → Γ y = none ∧ Pi (.pvar y) = none) → (x :: ys).Nodup →
      ys.length = σs.length → τ.NotMsg →
      Typed D O (Γ.ext x τ .g) Δ (Pi.insL ((ys.map Cap.pvar).zip σs)) P →
      Typed D O Γ Δ Pi Q →
      Typed D O Γ Δ Pi (.on k x ys P Q)
  /-- v0.13 (group): (spawn) with one more capability, `w : prom(std::outcome)`,
  which moves to the new group. -/
  | group {Γ : Ctx} {Δ : NCtx} {Pi : PCtx} {w : Cap} {q : Ref} {sig : List ParamTy}
      {es : List Actual} {P : Proc} :
      D.HasProcSig q sig → AllInputs sig → PArgs D Δ Γ sig es →
      ((pCaps sig es).map Prod.fst).Nodup →
      (∀ w' τ, (w', τ) ∈ pCaps sig es → Pi w' = some τ) →
      w ∉ (pCaps sig es).map Prod.fst → Pi w = some Ty.outcome →
      Typed D O Γ Δ (Pi.eraseL (w :: (pCaps sig es).map Prod.fst)) P →
      Typed D O Γ Δ Pi (.act (.group w q es) P)
  /-- v0.13 (newc): `ν` binds the channel and its two ends, three fresh names. -/
  | newce {Γ : Ctx} {Δ : NCtx} {Pi : PCtx} {c cp cm : Name} {μ : Ty} {κ : Nat} {P : Proc} :
      Δ c = none → Δ cp = none → Δ cm = none → c ≠ cp → c ≠ cm → cp ≠ cm →
      Typed D O Γ (((Δ.ext c (.ch μ)).ext cp (.snd μ)).ext cm (.rcv μ)) Pi P →
      Typed D O Γ Δ Pi (.newce c cp cm μ κ P)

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
