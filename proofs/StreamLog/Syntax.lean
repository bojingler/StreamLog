/-
StreamLog v0.10.1, §1: abstract syntax.

Representation. Variables and names are *named* (natural numbers), not de
Bruijn indices: the regression cases of §4.5 are about freshness, shadowing
and capture, so those side conditions must be visible in statements rather
than hidden in a binding representation. Processes are raw syntax; the spec
identifies them up to α-conversion, and every lemma here that needs a
"suitable representative" says so with an explicit freshness hypothesis.
-/

namespace StreamLog

/-- Local logic variables `x, y, z` (value variables and promise variables
share this one syntactic class, §2.1 "One namespace for variables"). -/
abbrev Var := Nat
/-- Channel and future names `c`, `φ`. Which one a name is, is decided by `Δ`. -/
abbrev Name := Nat
/-- Declared symbols: data types, constructors, predicates, procedures. -/
abbrev Sym := String

/-- Base types `ι` (§1.2): `int`, `rat`, `string`. -/
inductive BaseTy where
  | int | rat | string
  deriving DecidableEq, Repr

/-- Type parameters `π` (§1.1, §1.9): a number and the mark. `nf = false` is an
unrestricted parameter `α`, `nf = true` a name-free parameter `⋄α`. The mark is
part of the parameter, so `α` and `⋄α` are different parameters. -/
structure TParam where
  id : Nat
  nf : Bool
  deriving DecidableEq, Repr

/-- Value types `τ` (§1.2): base types, type parameters, instances
`δ(τ₁,…,τₙ)` of data declarations (`n = 0` for a declaration without
parameters), channels, futures and sets. -/
inductive Ty where
  | base (b : BaseTy)
  | param (π : TParam)
  | data (d : Sym) (args : List Ty)
  | ch (τ : Ty)
  | fut (τ : Ty)
  | set (τ : Ty)
  /-- v0.13: the send end `snd(μ)` of a channel with message type `μ`. -/
  | snd (τ : Ty)
  /-- v0.13: the receive end `rcv(μ)`. -/
  | rcv (τ : Ty)
  /-- v0.13: the message type `τ ; prom(σ₁),…,prom(σₙ)` of a channel whose messages
  carry `n ≥ 1` capabilities; for `n = 0` the message type is `τ` itself. Not a
  value type: it occurs only under `ch`, `snd` and `rcv`. -/
  | msg (τ : Ty) (σs : List Ty)
  deriving Repr

mutual
/-- Decidable equality of types (the derived handler does not apply to the
nested `List Ty`). -/
def Ty.decEq : (a b : Ty) → Decidable (a = b)
  | .base x, .base y =>
    if h : x = y then isTrue (by rw [h]) else isFalse (fun e => by cases e; exact h rfl)
  | .param x, .param y =>
    if h : x = y then isTrue (by rw [h]) else isFalse (fun e => by cases e; exact h rfl)
  | .data d xs, .data d' ys =>
    if h : d = d' then
      match Ty.decEqL xs ys with
      | isTrue h' => isTrue (by rw [h, h'])
      | isFalse h' => isFalse (fun e => by cases e; exact h' rfl)
    else isFalse (fun e => by cases e; exact h rfl)
  | .ch x, .ch y =>
    match Ty.decEq x y with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (fun e => by cases e; exact h rfl)
  | .fut x, .fut y =>
    match Ty.decEq x y with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (fun e => by cases e; exact h rfl)
  | .set x, .set y =>
    match Ty.decEq x y with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (fun e => by cases e; exact h rfl)
  | .snd x, .snd y =>
    match Ty.decEq x y with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (fun e => by cases e; exact h rfl)
  | .rcv x, .rcv y =>
    match Ty.decEq x y with
    | isTrue h => isTrue (by rw [h])
    | isFalse h => isFalse (fun e => by cases e; exact h rfl)
  | .msg x xs, .msg y ys =>
    match Ty.decEq x y with
    | isTrue h =>
      match Ty.decEqL xs ys with
      | isTrue h' => isTrue (by rw [h, h'])
      | isFalse h' => isFalse (fun e => by cases e; exact h' rfl)
    | isFalse h => isFalse (fun e => by cases e; exact h rfl)
  | .base _, .param _ => isFalse nofun
  | .base _, .data _ _ => isFalse nofun
  | .base _, .ch _ => isFalse nofun
  | .base _, .fut _ => isFalse nofun
  | .base _, .set _ => isFalse nofun
  | .base _, .snd _ => isFalse nofun
  | .base _, .rcv _ => isFalse nofun
  | .base _, .msg _ _ => isFalse nofun
  | .param _, .base _ => isFalse nofun
  | .param _, .data _ _ => isFalse nofun
  | .param _, .ch _ => isFalse nofun
  | .param _, .fut _ => isFalse nofun
  | .param _, .set _ => isFalse nofun
  | .param _, .snd _ => isFalse nofun
  | .param _, .rcv _ => isFalse nofun
  | .param _, .msg _ _ => isFalse nofun
  | .data _ _, .base _ => isFalse nofun
  | .data _ _, .param _ => isFalse nofun
  | .data _ _, .ch _ => isFalse nofun
  | .data _ _, .fut _ => isFalse nofun
  | .data _ _, .set _ => isFalse nofun
  | .data _ _, .snd _ => isFalse nofun
  | .data _ _, .rcv _ => isFalse nofun
  | .data _ _, .msg _ _ => isFalse nofun
  | .ch _, .base _ => isFalse nofun
  | .ch _, .param _ => isFalse nofun
  | .ch _, .data _ _ => isFalse nofun
  | .ch _, .fut _ => isFalse nofun
  | .ch _, .set _ => isFalse nofun
  | .ch _, .snd _ => isFalse nofun
  | .ch _, .rcv _ => isFalse nofun
  | .ch _, .msg _ _ => isFalse nofun
  | .fut _, .base _ => isFalse nofun
  | .fut _, .param _ => isFalse nofun
  | .fut _, .data _ _ => isFalse nofun
  | .fut _, .ch _ => isFalse nofun
  | .fut _, .set _ => isFalse nofun
  | .fut _, .snd _ => isFalse nofun
  | .fut _, .rcv _ => isFalse nofun
  | .fut _, .msg _ _ => isFalse nofun
  | .set _, .base _ => isFalse nofun
  | .set _, .param _ => isFalse nofun
  | .set _, .data _ _ => isFalse nofun
  | .set _, .ch _ => isFalse nofun
  | .set _, .fut _ => isFalse nofun
  | .set _, .snd _ => isFalse nofun
  | .set _, .rcv _ => isFalse nofun
  | .set _, .msg _ _ => isFalse nofun
  | .snd _, .base _ => isFalse nofun
  | .snd _, .param _ => isFalse nofun
  | .snd _, .data _ _ => isFalse nofun
  | .snd _, .ch _ => isFalse nofun
  | .snd _, .fut _ => isFalse nofun
  | .snd _, .set _ => isFalse nofun
  | .snd _, .rcv _ => isFalse nofun
  | .snd _, .msg _ _ => isFalse nofun
  | .rcv _, .base _ => isFalse nofun
  | .rcv _, .param _ => isFalse nofun
  | .rcv _, .data _ _ => isFalse nofun
  | .rcv _, .ch _ => isFalse nofun
  | .rcv _, .fut _ => isFalse nofun
  | .rcv _, .set _ => isFalse nofun
  | .rcv _, .snd _ => isFalse nofun
  | .rcv _, .msg _ _ => isFalse nofun
  | .msg _ _, .base _ => isFalse nofun
  | .msg _ _, .param _ => isFalse nofun
  | .msg _ _, .data _ _ => isFalse nofun
  | .msg _ _, .ch _ => isFalse nofun
  | .msg _ _, .fut _ => isFalse nofun
  | .msg _ _, .set _ => isFalse nofun
  | .msg _ _, .snd _ => isFalse nofun
  | .msg _ _, .rcv _ => isFalse nofun
def Ty.decEqL : (xs ys : List Ty) → Decidable (xs = ys)
  | [], [] => isTrue rfl
  | [], _ :: _ => isFalse nofun
  | _ :: _, [] => isFalse nofun
  | x :: xs, y :: ys =>
    match Ty.decEq x y with
    | isTrue h =>
      match Ty.decEqL xs ys with
      | isTrue h' => isTrue (by rw [h, h'])
      | isFalse h' => isFalse (fun e => by cases e; exact h' rfl)
    | isFalse h => isFalse (fun e => by cases e; exact h rfl)
end

instance : DecidableEq Ty := Ty.decEq

/-- An instance substitution `σ` (§1.9), as a total map from type parameters
to types; a parameter that `σ` does not concern is sent to itself
(`Ty.param`). That it maps name-free parameters to name-free types is the
predicate `InstSubst` (`Typing.lean`). -/
abbrev Inst := TParam → Ty

/-- A declared predicate or procedure **at an instance**: the symbol and the
instance substitution at which the call is typed (§2.3, §2.5).

The specification does not write instances in programs (§1.9); §4 reads
"the signature" at a call as "the instance at which that call is typed", and
R-PROC and S-CALL take a variant of the clause *at that instance* (§4, *Type
parameters*). That instance depends on a typing derivation, not on the term,
so the mechanization records it at the call, as the binder types are recorded
at the binders: the typing rules require the call to be typed at its recorded
instance, and the only rules that consult it are R-PROC and S-CALL, to choose
the variant, whose written types are the only thing it affects. -/
structure Ref where
  sym : Sym
  inst : Inst

instance : Repr Ref := ⟨fun r _ => repr r.sym⟩

/-- The identity instance substitution. -/
def Inst.id : Inst := Ty.param

/-- A symbol at the identity instance (for symbols without type parameters
this is the only instance). -/
def Ref.plain (s : Sym) : Ref := ⟨s, Inst.id⟩

/-! ### Instance substitution on types (§1.9) -/

mutual
/-- `τσ`: every type parameter `π` in `τ` replaced by `σ π`. -/
def Ty.isubst (σ : Inst) : Ty → Ty
  | .base b => .base b
  | .param π => σ π
  | .data d args => .data d (Ty.isubstL σ args)
  | .ch τ => .ch (τ.isubst σ)
  | .fut τ => .fut (τ.isubst σ)
  | .set τ => .set (τ.isubst σ)
  | .snd τ => .snd (τ.isubst σ)
  | .rcv τ => .rcv (τ.isubst σ)
  | .msg τ σs => .msg (τ.isubst σ) (Ty.isubstL σ σs)
/-- `τ̄σ`, componentwise. -/
def Ty.isubstL (σ : Inst) : List Ty → List Ty
  | [] => []
  | τ :: τs => τ.isubst σ :: Ty.isubstL σ τs
end

/-- The composite of instance substitutions: first `σ'`, then `σ`. -/
def Inst.comp (σ' σ : Inst) : Inst := fun π => (σ' π).isubst σ

/-- `σ` applied to the instance recorded at a call. -/
def Ref.tsubst (σ : Inst) (r : Ref) : Ref := ⟨r.sym, r.inst.comp σ⟩

/-- Constants `a`: literals of base types and nullary constructors.

`int n` is the integer `n`, which is a value of type `int` and of type `rat`
(§1.2: the integers are among the rationals). `rat q` is a rational that is
**not** an integer; typing admits it only with denominator `≠ 1` (`ConstTy`),
so every value of type `rat` has exactly one term. A rational literal such as
`4/2` is a matter of the front end: it denotes the integer `2`, which is
`int 2` here (§1.2, (lit); ascriptions are removed before §3 and §4). -/
inductive Const where
  | int (n : Int)
  | rat (q : Rat)
  | str (s : String)
  | sym (a : Sym)
  deriving DecidableEq, Repr

/-- Terms (§1.3). A set value is a list of its elements; that the elements are
values is enforced by typing (rule (set) types them in the empty context).
The canonical order of set values plays no role in the static layer and is
not modelled here. -/
inductive Term where
  | var (x : Var)
  | const (a : Const)
  | con (g : Sym) (args : List Term)
  | name (n : Name)
  | setv (vs : List Term)
  deriving Repr

/-- A substitution is a finite-domain map, represented as a partial function;
`dom θ = {x | θ x ≠ none}`. -/
abbrev Subst := Var → Option Term

namespace Subst
def app (θ : Subst) (x : Var) : Term := (θ x).getD (.var x)
def empty : Subst := fun _ => none
def single (x : Var) (t : Term) : Subst := fun y => if y = x then some t else none
def erase (θ : Subst) (x : Var) : Subst := fun y => if y = x then none else θ y
def upd (θ : Subst) (x : Var) (t : Term) : Subst := fun y => if y = x then some t else θ y
/-- `θ` without the variables `xs`: the binders of an aggregate's tuple (v0.12). -/
def eraseL (θ : Subst) : List Var → Subst
  | [] => θ
  | x :: xs => (θ.erase x).eraseL xs
end Subst

namespace Term

mutual
/-- The variables of a term, with multiplicity. -/
def vars : Term → List Var
  | .var x => [x]
  | .const _ => []
  | .con _ args => varsL args
  | .name _ => []
  | .setv vs => varsL vs
def varsL : List Term → List Var
  | [] => []
  | t :: ts => t.vars ++ varsL ts
end

mutual
/-- The names occurring in a term. -/
def names : Term → List Name
  | .var _ => []
  | .const _ => []
  | .con _ args => namesL args
  | .name n => [n]
  | .setv vs => namesL vs
def namesL : List Term → List Name
  | [] => []
  | t :: ts => t.names ++ namesL ts
end

mutual
/-- Application of a substitution to a term. -/
def subst (θ : Subst) : Term → Term
  | .var x => θ.app x
  | .const a => .const a
  | .con g args => .con g (substL θ args)
  | .name n => .name n
  | .setv vs => .setv (substL θ vs)
def substL (θ : Subst) : List Term → List Term
  | [] => []
  | t :: ts => t.subst θ :: substL θ ts
end

/-- Ground terms are the variable-free ones (§1.3). -/
def ground (t : Term) : Prop := t.vars = []

end Term

/-- Write-capability positions `w ::= φ! | y` (§1.3). -/
inductive Cap where
  | fut (φ : Name)
  | pvar (y : Var)
  deriving DecidableEq, Repr

/-- Procedure actuals `e ::= t | w`. -/
inductive Actual where
  | tm (t : Term)
  | cap (w : Cap)
  deriving Repr

/-- Pure predicate symbols (§1.1): a **built-in** symbol (§1.8), spelled as
the specification spells it (`"member"`, `"int::div"`, …), or a symbol
declared by `pred` or `table`. The two classes are disjoint by construction:
the constructor, not the spelling, says which class a symbol is in, which is
what reserving `member` and the qualified names `ns::name` achieves in the
specification. Which built-ins exist, with which schema and interpretation,
is a parameter (`Decls.builtinSig`, `Program.interp`, `Program.completions`).
A declared predicate carries the instance at which the call is typed (`Ref`);
a built-in does not, since its interpretation is one for all instances (B4). -/
inductive PredSym where
  | builtin (b : Sym)
  | user (p : Ref)
  deriving Repr

/-- A predicate symbol with the instance recorded at it forgotten (Lemma 10(d)). -/
def PredSym.erase : PredSym → PredSym
  | .builtin b => .builtin b
  | .user r => .user (.plain r.sym)

/-- The built-in `member` (§1.6, §1.8). -/
abbrev PredSym.member : PredSym := .builtin "member"

/-- The aggregates of v0.12 (§1.4). -/
inductive AggKind where
  | count | sum | min | max
  deriving DecidableEq, Repr

/-- Pure goals (§1.4). Since v0.12 also a negated call `¬p(ū)` and an aggregate
`(d = k{z̄:τ̄ | p(ū)})`, whose tuple variables `z̄` are bound in the atom only. The results
proved for v0.11 are about goals without them (`Goal.Positive`). -/
inductive Goal where
  | nil
  | unify (t₁ t₂ : Term) (G : Goal)
  | call (p : PredSym) (args : List Term) (G : Goal)
  | ex (x : Var) (τ : Ty) (G : Goal)
  | neg (p : PredSym) (args : List Term) (G : Goal)
  | agg (k : AggKind) (d : Term) (zs : List (Var × Ty)) (p : PredSym) (args : List Term) (G : Goal)
  deriving Repr

/-- A goal of v0.11: no negated call and no aggregate. -/
def Goal.Positive : Goal → Prop
  | .nil => True
  | .unify _ _ G => G.Positive
  | .call _ _ G => G.Positive
  | .ex _ _ G => G.Positive
  | .neg _ _ _ => False
  | .agg _ _ _ _ _ _ => False

inductive AllKind where
  | dfs | tabled | gpu
  deriving DecidableEq, Repr

/-- Actions (§1.5). The channel/future position `k` is a term; typing
restricts it to a variable or a name. -/
inductive Action where
  | send (k t : Term)
  | recv (k : Term) (x : Var)
  | unify (t₁ t₂ : Term)
  | bind (w : Cap) (t : Term)
  | wait (k : Term) (x : Var)
  | call (q : Ref) (args : List Actual)
  | spawn (q : Ref) (args : List Actual)
  | once (p : PredSym) (args : List Term)
  | all (kind : AllKind) (d t : Term) (p : PredSym) (args : List Term)
  /-- v0.13: `k⟨t ; w̄⟩`, a send whose message carries the capabilities `w̄`
  (`n = 0` included; the v0.13 relations use this form for every send). -/
  | sendc (k t : Term) (ws : List Cap)
  /-- v0.13: `group w q(ē)`: `q(ē)` in a new task, the first member of a new group
  that resolves `w` with its outcome. -/
  | group (w : Cap) (q : Ref) (args : List Actual)
  deriving Repr

/-- Processes (§1.5). -/
inductive Proc where
  | nil
  | act (a : Action) (P : Proc)
  | ite (p : PredSym) (args : List Term) (P Q : Proc)
  | par (P Q : Proc)
  | newc (c : Name) (τ : Ty) (κ : Nat) (P : Proc)
  | newf (φ : Name) (τ : Ty) (P : Proc)
  | ex (x : Var) (τ : Ty) (P : Proc)
  /-- v0.13: `k(x ; ȳ) . P`, a receive that binds the value to `x` and the
  capabilities of the message to the promise variables `ȳ` (the v0.13 relations use
  this form for every receive). A process constructor, not an action, because it
  binds promise variables. -/
  | recvc (k : Term) (x : Var) (ys : List Var) (P : Proc)
  /-- v0.13: `on k(x ; ȳ) then P else Q`. -/
  | on (k : Term) (x : Var) (ys : List Var) (P Q : Proc)
  /-- v0.13: `(νc:τ,κ) P`, which binds the channel `c` and its two ends, the send
  end `c⁺` and the receive end `c⁻`: three names (§1.3), written here `c cp cm`. -/
  | newce (c cp cm : Name) (τ : Ty) (κ : Nat) (P : Proc)
  deriving Repr

/-! ### Binders -/

/-- The variable bound by an action: `bv(k(x)) = bv(wait k(x)) = {x}` (§1.7). -/
def Action.bv : Action → Option Var
  | .recv _ x => some x
  | .wait _ x => some x
  | _ => none

/-- All variable binders of a process (`∃`, receive, `wait`; since v0.13 also the
promise variables a receive binds, which are fresh for both contexts, §2.1). -/
def Proc.bv : Proc → List Var
  | .nil => []
  | .act a P => (match a.bv with | some x => [x] | none => []) ++ P.bv
  | .ite _ _ P Q => P.bv ++ Q.bv
  | .par P Q => P.bv ++ Q.bv
  | .newc _ _ _ P => P.bv
  | .newf _ _ P => P.bv
  | .ex x _ P => x :: P.bv
  | .recvc _ x ys P => x :: (ys ++ P.bv)
  | .on _ x ys P Q => x :: (ys ++ (P.bv ++ Q.bv))
  | .newce _ _ _ _ _ P => P.bv

/-- All name binders of a process (`ν`). -/
def Proc.bn : Proc → List Name
  | .nil => []
  | .act _ P => P.bn
  | .ite _ _ P Q => P.bn ++ Q.bn
  | .par P Q => P.bn ++ Q.bn
  | .newc c _ _ P => c :: P.bn
  | .newf φ _ P => φ :: P.bn
  | .ex _ _ P => P.bn
  | .recvc _ _ _ P => P.bn
  | .on _ _ _ P Q => P.bn ++ Q.bn
  | .newce c cp cm _ _ P => c :: cp :: cm :: P.bn

def Goal.bv : Goal → List Var
  | .nil => []
  | .unify _ _ G => G.bv
  | .call _ _ G => G.bv
  | .ex x _ G => x :: G.bv
  | .neg _ _ G => G.bv
  | .agg _ _ zs _ _ G => zs.map Prod.fst ++ G.bv

/-- A sequential body contains no `|` (§1.6). -/
def Proc.Seq : Proc → Prop
  | .nil => True
  | .act _ P => P.Seq
  | .ite _ _ P Q => P.Seq ∧ Q.Seq
  | .par _ _ => False
  | .newc _ _ _ P => P.Seq
  | .newf _ _ P => P.Seq
  | .ex _ _ P => P.Seq
  | .recvc _ _ _ P => P.Seq
  | .on _ _ _ P Q => P.Seq ∧ Q.Seq
  | .newce _ _ _ _ _ P => P.Seq

/-! ### Value substitution

Substitution replaces free occurrences only: under a binder `x` it continues
with `θ.erase x`. It does **not** rename binders, so it is capture-avoiding
only for representatives whose binders are apart from the image of `θ`; the
lemmas state that hypothesis (or derive it from typing). A value substitution
never touches a write-capability position (§4.2, "Mixed contexts"). -/

def Actual.subst (θ : Subst) : Actual → Actual
  | .tm t => .tm (t.subst θ)
  | .cap w => .cap w

def Action.subst (θ : Subst) : Action → Action
  | .send k t => .send (k.subst θ) (t.subst θ)
  | .recv k x => .recv (k.subst θ) x
  | .unify t₁ t₂ => .unify (t₁.subst θ) (t₂.subst θ)
  | .bind w t => .bind w (t.subst θ)
  | .wait k x => .wait (k.subst θ) x
  | .call q args => .call q (args.map (Actual.subst θ))
  | .spawn q args => .spawn q (args.map (Actual.subst θ))
  | .once p ū => .once p (Term.substL θ ū)
  | .all kd d t p ū => .all kd (d.subst θ) (t.subst θ) p (Term.substL θ ū)
  | .sendc k t ws => .sendc (k.subst θ) (t.subst θ) ws
  | .group w q args => .group w q (args.map (Actual.subst θ))

/-- The substitution that acts under the binder of an action. -/
def Subst.under (θ : Subst) (a : Action) : Subst :=
  match a.bv with
  | some x => θ.erase x
  | none => θ

def Proc.subst (θ : Subst) : Proc → Proc
  | .nil => .nil
  | .act a P => .act (a.subst θ) (P.subst (θ.under a))
  | .ite p ū P Q => .ite p (Term.substL θ ū) (P.subst θ) (Q.subst θ)
  | .par P Q => .par (P.subst θ) (Q.subst θ)
  | .newc c τ κ P => .newc c τ κ (P.subst θ)
  | .newf φ τ P => .newf φ τ (P.subst θ)
  | .ex x τ P => .ex x τ (P.subst (θ.erase x))
  | .recvc k x ys P => .recvc (k.subst θ) x ys (P.subst (θ.erase x))
  | .on k x ys P Q => .on (k.subst θ) x ys (P.subst (θ.erase x)) (Q.subst θ)
  | .newce c cp cm τ κ P => .newce c cp cm τ κ (P.subst θ)

def Goal.subst (θ : Subst) : Goal → Goal
  | .nil => .nil
  | .unify t₁ t₂ G => .unify (t₁.subst θ) (t₂.subst θ) (G.subst θ)
  | .call p ū G => .call p (Term.substL θ ū) (G.subst θ)
  | .ex x τ G => .ex x τ (G.subst (θ.erase x))
  | .neg p ū G => .neg p (Term.substL θ ū) (G.subst θ)
  | .agg k d zs p ū G =>
      .agg k (d.subst θ) zs p (Term.substL (θ.eraseL (zs.map Prod.fst)) ū) (G.subst θ)

/-! ### Parameters of a type; closed types (§1.2) -/

mutual
/-- The type parameters that occur in a type. -/
def Ty.params : Ty → List TParam
  | .base _ => []
  | .param π => [π]
  | .data _ args => Ty.paramsL args
  | .ch τ => τ.params
  | .fut τ => τ.params
  | .set τ => τ.params
  | .snd τ => τ.params
  | .rcv τ => τ.params
  | .msg τ σs => τ.params ++ Ty.paramsL σs
def Ty.paramsL : List Ty → List TParam
  | [] => []
  | τ :: τs => τ.params ++ Ty.paramsL τs
end

/-- A type is **closed** if no type parameter occurs in it (§1.2). -/
def Ty.Closed (τ : Ty) : Prop := τ.params = []

/-- An instance substitution is closed if every type in its range is closed. -/
def Inst.Closed (σ : Inst) : Prop := ∀ π, (σ π).Closed

/-! ### Instance substitution on syntax (§1.9, Lemma 10(a))

`σ` acts on the types written in binders and on the instances recorded at
calls; it does not touch terms, which carry no types. -/

def PredSym.tsubst (σ : Inst) : PredSym → PredSym
  | .builtin b => .builtin b
  | .user p => .user (p.tsubst σ)

/-- `σ` on the instances recorded in an action; terms are not changed. -/
def Action.tsubst (σ : Inst) : Action → Action
  | .call q args => .call (q.tsubst σ) args
  | .spawn q args => .spawn (q.tsubst σ) args
  | .once p ū => .once (p.tsubst σ) ū
  | .all kd d t p ū => .all kd d t (p.tsubst σ) ū
  | .group w q args => .group w (q.tsubst σ) args
  | a => a

/-- `Pσ`: `σ` applied to the types written in binders and to the instances
recorded at calls, and nowhere else (Lemma 10(a)). -/
def Proc.tsubst (σ : Inst) : Proc → Proc
  | .nil => .nil
  | .act a P => .act (a.tsubst σ) (P.tsubst σ)
  | .ite p ū P Q => .ite (p.tsubst σ) ū (P.tsubst σ) (Q.tsubst σ)
  | .par P Q => .par (P.tsubst σ) (Q.tsubst σ)
  | .newc c τ κ P => .newc c (τ.isubst σ) κ (P.tsubst σ)
  | .newf φ τ P => .newf φ (τ.isubst σ) (P.tsubst σ)
  | .ex x τ P => .ex x (τ.isubst σ) (P.tsubst σ)
  | .recvc k x ys P => .recvc k x ys (P.tsubst σ)
  | .on k x ys P Q => .on k x ys (P.tsubst σ) (Q.tsubst σ)
  | .newce c cp cm τ κ P => .newce c cp cm (τ.isubst σ) κ (P.tsubst σ)

/-- `Gσ`. -/
def Goal.tsubst (σ : Inst) : Goal → Goal
  | .nil => .nil
  | .unify t₁ t₂ G => .unify t₁ t₂ (G.tsubst σ)
  | .call p ū G => .call (p.tsubst σ) ū (G.tsubst σ)
  | .ex x τ G => .ex x (τ.isubst σ) (G.tsubst σ)
  | .neg p ū G => .neg (p.tsubst σ) ū (G.tsubst σ)
  | .agg k d zs p ū G => .agg k d (zs.map fun z => (z.1, z.2.isubst σ)) (p.tsubst σ) ū (G.tsubst σ)

/-! ### Capability substitution

`[ȳ ↦ w̄]` on promise parameters. It is given on promise *variables*; concrete
capabilities `φ!` are fixed by construction, as Lemma 2(i) requires. Promise
variables are bound by clause heads and, since v0.13, by the receives `k(x ; ȳ)` and
`on k(x ; ȳ)`, under which `ρ` continues without `ȳ`; `ν`-bound futures must be apart
from the range (hypothesis where used). -/

abbrev CapSubst := Var → Option Cap

/-- `ρ` without the promise variables `ys` (under the binders of a v0.13 receive). -/
def CapSubst.eraseL (ρ : CapSubst) (ys : List Var) : CapSubst :=
  fun y => if y ∈ ys then none else ρ y

def Cap.csubst (ρ : CapSubst) : Cap → Cap
  | .fut φ => .fut φ
  | .pvar y => (ρ y).getD (.pvar y)

def Actual.csubst (ρ : CapSubst) : Actual → Actual
  | .tm t => .tm t
  | .cap w => .cap (w.csubst ρ)

def Action.csubst (ρ : CapSubst) : Action → Action
  | .bind w t => .bind (w.csubst ρ) t
  | .call q args => .call q (args.map (Actual.csubst ρ))
  | .spawn q args => .spawn q (args.map (Actual.csubst ρ))
  | .sendc k t ws => .sendc k t (ws.map (Cap.csubst ρ))
  | .group w q args => .group (w.csubst ρ) q (args.map (Actual.csubst ρ))
  | a => a

def Proc.csubst (ρ : CapSubst) : Proc → Proc
  | .nil => .nil
  | .act a P => .act (a.csubst ρ) (P.csubst ρ)
  | .ite p ū P Q => .ite p ū (P.csubst ρ) (Q.csubst ρ)
  | .par P Q => .par (P.csubst ρ) (Q.csubst ρ)
  | .newc c τ κ P => .newc c τ κ (P.csubst ρ)
  | .newf φ τ P => .newf φ τ (P.csubst ρ)
  | .ex x τ P => .ex x τ (P.csubst ρ)
  | .recvc k x ys P => .recvc k x ys (P.csubst (ρ.eraseL ys))
  | .on k x ys P Q => .on k x ys (P.csubst (ρ.eraseL ys)) (Q.csubst ρ)
  | .newce c cp cm τ κ P => .newce c cp cm τ κ (P.csubst ρ)

/-! ### Continuation threading `▹` (§1.7)

Defined on raw syntax, i.e. on a representative whose binders already satisfy
the side conditions of §1.7; the conditions are hypotheses of the lemmas that
use `▹`. On a body that is not sequential the operation is not defined by the
spec; `thread` leaves a `|` alone. -/

def Proc.thread : Proc → Proc → Proc
  | .nil, P => P
  | .act a B, P => .act a (B.thread P)
  | .ite p ū B₁ B₂, P => .ite p ū (B₁.thread P) (B₂.thread P)
  | .par B₁ B₂, _ => .par B₁ B₂
  | .newc c τ κ B, P => .newc c τ κ (B.thread P)
  | .newf φ τ B, P => .newf φ τ (B.thread P)
  | .ex x τ B, P => .ex x τ (B.thread P)
  | .recvc k x ys B, P => .recvc k x ys (B.thread P)
  | .on k x ys B₁ B₂, P => .on k x ys (B₁.thread P) (B₂.thread P)
  | .newce c cp cm τ κ B, P => .newce c cp cm τ κ (B.thread P)

def Goal.thread : Goal → Goal → Goal
  | .nil, G => G
  | .unify t₁ t₂ B, G => .unify t₁ t₂ (B.thread G)
  | .call p ū B, G => .call p ū (B.thread G)
  | .ex x τ B, G => .ex x τ (B.thread G)
  | .neg p ū B, G => .neg p ū (B.thread G)
  | .agg k d zs p ū B, G => .agg k d zs p ū (B.thread G)

infixr:65 " ▹ " => Proc.thread
infixr:65 " ▹ₚ " => Goal.thread

/-! ### Free write capabilities `fwc` (§3.3), with promise variables -/

def Actual.caps : List Actual → List Cap
  | [] => []
  | .tm _ :: es => Actual.caps es
  | .cap w :: es => w :: Actual.caps es

/-- The capabilities an action mentions. -/
def Action.caps : Action → List Cap
  | .bind w _ => [w]
  | .call _ args => Actual.caps args
  | .spawn _ args => Actual.caps args
  | .sendc _ _ ws => ws
  | .group w _ args => w :: Actual.caps args
  | _ => []

/-- v0.13: the promise variables that the receives of a process bind. -/
def Proc.pbv : Proc → List Var
  | .nil => []
  | .act _ P => P.pbv
  | .ite _ _ P Q => P.pbv ++ Q.pbv
  | .par P Q => P.pbv ++ Q.pbv
  | .newc _ _ _ P => P.pbv
  | .newf _ _ P => P.pbv
  | .ex _ _ P => P.pbv
  | .recvc _ _ ys P => ys ++ P.pbv
  | .on _ _ ys P Q => ys ++ (P.pbv ++ Q.pbv)
  | .newce _ _ _ _ _ P => P.pbv

/-- Free capabilities of a process: every `φ!` outside the scope of its own
`(νφ:τ)`, and every promise variable outside the scope of a v0.13 receive that
binds it. -/
def Proc.fcaps : Proc → List Cap
  | .nil => []
  | .act a P => a.caps ++ P.fcaps
  | .ite _ _ P Q => P.fcaps ++ Q.fcaps
  | .par P Q => P.fcaps ++ Q.fcaps
  | .newc _ _ _ P => P.fcaps
  | .newf φ _ P => P.fcaps.filter (fun w => w ≠ .fut φ)
  | .ex _ _ P => P.fcaps
  | .recvc _ _ ys P => P.fcaps.filter (fun w => w ∉ ys.map Cap.pvar)
  | .on _ _ ys P Q => P.fcaps.filter (fun w => w ∉ ys.map Cap.pvar) ++ Q.fcaps
  | .newce _ _ _ _ _ P => P.fcaps

end StreamLog
