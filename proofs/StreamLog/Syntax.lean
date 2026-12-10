/-
StreamLog v0.9, §1: abstract syntax.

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

inductive BaseTy where
  | int | string
  deriving DecidableEq, Repr

/-- Value types `τ` (§1.2). -/
inductive Ty where
  | base (b : BaseTy)
  | data (d : Sym)
  | ch (τ : Ty)
  | fut (τ : Ty)
  | set (τ : Ty)
  deriving DecidableEq, Repr

/-- Constants `a`: literals of base types and nullary constructors. -/
inductive Const where
  | int (n : Int)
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
is a parameter (`Decls.builtinSig`, `Program.interp`, `Program.completions`). -/
inductive PredSym where
  | builtin (b : Sym)
  | user (p : Sym)
  deriving DecidableEq, Repr

/-- The built-in `member` (§1.6, §1.8). -/
abbrev PredSym.member : PredSym := .builtin "member"

/-- Pure goals (§1.4). -/
inductive Goal where
  | nil
  | unify (t₁ t₂ : Term) (G : Goal)
  | call (p : PredSym) (args : List Term) (G : Goal)
  | ex (x : Var) (τ : Ty) (G : Goal)
  deriving Repr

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
  | call (q : Sym) (args : List Actual)
  | spawn (q : Sym) (args : List Actual)
  | once (p : PredSym) (args : List Term)
  | all (kind : AllKind) (d t : Term) (p : PredSym) (args : List Term)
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
  deriving Repr

/-! ### Binders -/

/-- The variable bound by an action: `bv(k(x)) = bv(wait k(x)) = {x}` (§1.7). -/
def Action.bv : Action → Option Var
  | .recv _ x => some x
  | .wait _ x => some x
  | _ => none

/-- All value-variable binders of a process (`∃`, receive, `wait`). -/
def Proc.bv : Proc → List Var
  | .nil => []
  | .act a P => (match a.bv with | some x => [x] | none => []) ++ P.bv
  | .ite _ _ P Q => P.bv ++ Q.bv
  | .par P Q => P.bv ++ Q.bv
  | .newc _ _ _ P => P.bv
  | .newf _ _ P => P.bv
  | .ex x _ P => x :: P.bv

/-- All name binders of a process (`ν`). -/
def Proc.bn : Proc → List Name
  | .nil => []
  | .act _ P => P.bn
  | .ite _ _ P Q => P.bn ++ Q.bn
  | .par P Q => P.bn ++ Q.bn
  | .newc c _ _ P => c :: P.bn
  | .newf φ _ P => φ :: P.bn
  | .ex _ _ P => P.bn

def Goal.bv : Goal → List Var
  | .nil => []
  | .unify _ _ G => G.bv
  | .call _ _ G => G.bv
  | .ex x _ G => x :: G.bv

/-- A sequential body contains no `|` (§1.6). -/
def Proc.Seq : Proc → Prop
  | .nil => True
  | .act _ P => P.Seq
  | .ite _ _ P Q => P.Seq ∧ Q.Seq
  | .par _ _ => False
  | .newc _ _ _ P => P.Seq
  | .newf _ _ P => P.Seq
  | .ex _ _ P => P.Seq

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

def Goal.subst (θ : Subst) : Goal → Goal
  | .nil => .nil
  | .unify t₁ t₂ G => .unify (t₁.subst θ) (t₂.subst θ) (G.subst θ)
  | .call p ū G => .call p (Term.substL θ ū) (G.subst θ)
  | .ex x τ G => .ex x τ (G.subst (θ.erase x))

/-! ### Capability substitution

`[ȳ ↦ w̄]` on promise parameters. It is given on promise *variables*; concrete
capabilities `φ!` are fixed by construction, as Lemma 2(i) requires. Promise
variables are bound only by clause heads, so there is no binder to respect;
`ν`-bound futures must be apart from the range (hypothesis where used). -/

abbrev CapSubst := Var → Option Cap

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
  | a => a

def Proc.csubst (ρ : CapSubst) : Proc → Proc
  | .nil => .nil
  | .act a P => .act (a.csubst ρ) (P.csubst ρ)
  | .ite p ū P Q => .ite p ū (P.csubst ρ) (Q.csubst ρ)
  | .par P Q => .par (P.csubst ρ) (Q.csubst ρ)
  | .newc c τ κ P => .newc c τ κ (P.csubst ρ)
  | .newf φ τ P => .newf φ τ (P.csubst ρ)
  | .ex x τ P => .ex x τ (P.csubst ρ)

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

def Goal.thread : Goal → Goal → Goal
  | .nil, G => G
  | .unify t₁ t₂ B, G => .unify t₁ t₂ (B.thread G)
  | .call p ū B, G => .call p ū (B.thread G)
  | .ex x τ B, G => .ex x τ (B.thread G)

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
  | _ => []

/-- Free capabilities of a process: every `φ!` outside the scope of its own
`(νφ:τ)`, and every promise variable. -/
def Proc.fcaps : Proc → List Cap
  | .nil => []
  | .act a P => a.caps ++ P.fcaps
  | .ite _ _ P Q => P.fcaps ++ Q.fcaps
  | .par P Q => P.fcaps ++ Q.fcaps
  | .newc _ _ _ P => P.fcaps
  | .newf φ _ P => P.fcaps.filter (fun w => w ≠ .fut φ)
  | .ex _ _ P => P.fcaps

end StreamLog
