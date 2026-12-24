/-
StreamLog v0.13.12, §2.6 and §3.6: **the definition of a flat predicate (`Flat36`) on the cases
that the specification decides**.

```
data node = a | b               data pair(α, β) = pair(α, β)
table weight(-node, -int)       weight(a, 1).
```

* N53, `cost_flat`: `cost(x, k) :- (∃w:int) weight(x, w) . int::mul(w, 2, k) . 0` is flat: a
  computing built-in in a group that is not recursive.
* N54, `hop_flat`: `hop(e, x, y) :- member(pair(x, y), e) . 0` and
  `hop(e, x, y) :- (∃z:node) member(pair(x, z), e) . hop(e, z, y) . 0` are flat: a relation position
  at a record type, a constructor pattern, and a relation parameter passed on in recursion.
* N52, `n_not_flat`: `n(x) :- (x = 0) . 0` and `n(x) :- (∃y:int) n(y) . int::add(y, 1, x) . 0` are
  not flat: a computing built-in in a recursive group.
* N55, `size_not_flat`, `both_not_flat`: `size(s, n) :- set::card(s, n) . 0`, where the relation
  parameter occurs outside `member`, and `both(e, p) :- member(p, e) . 0` at `set(pair(node,node))`,
  where the pattern at a record type is a variable, are not flat.
-/
import StreamLog.Flat13
import StreamLog.RegressionTP

namespace StreamLog

namespace RFl

open Fx FxT

def nodeT : Ty := .data "node" []
def pairT : Ty := .data "pair" [nodeT, nodeT]
def pairV (t u : Term) : Term := .con "pair" [t, u]
def β : TParam := ⟨1, false⟩

/-- `set::card : +set(⋄α) × −int` -/
def cardSchema : Schema := [(.inp, .set (nfParam 0)), (.out, int)]

def weightSig : List (IO × Ty) := [(.out, nodeT), (.out, int)]
def hopSig : List (IO × Ty) := [(.inp, .set pairT), (.out, nodeT), (.out, nodeT)]
def nSig : List (IO × Ty) := [(.out, int)]
def sizeSig : List (IO × Ty) := [(.inp, .set nodeT), (.out, int)]
def bothSig : List (IO × Ty) := [(.inp, .set pairT), (.out, pairT)]

def D : Decls :=
  { D0 with
    dataParams := fun δ => if δ = "node" then some [] else if δ = "pair" then some [α, β] else none
    constOf := fun a => if a = "a" ∨ a = "b" then some "node" else none
    conSig := fun g => if g = "pair" then some ([.param α, .param β], "pair") else none
    predSig := fun q => if q = "weight" ∨ q = "cost" then some weightSig
      else if q = "hop" then some hopSig else if q = "n" then some nSig
      else if q = "size" then some sizeSig else if q = "both" then some bothSig else none
    builtinSig := fun b => if b = "member" then some memberSchema
      else if b = "int::add" ∨ b = "int::mul" then some addSchema
      else if b = "set::card" then some cardSchema else none }

def cls (q : Sym) : List (List Var × Goal) :=
  if q = "weight" then
    [([0, 1], .unify (.var 0) (.const (.sym "a")) (.unify (.var 1) (lit 1) .nil))]
  else if q = "cost" then
    [([0, 1], .ex 2 int (.call (.user (.plain "weight")) [.var 0, .var 2]
      (.call (.builtin "int::mul") [.var 2, lit 2, .var 1] .nil)))]
  else if q = "hop" then
    [([0, 1, 2], .call .member [pairV (.var 1) (.var 2), .var 0] .nil),
     ([0, 1, 2], .ex 3 nodeT (.call .member [pairV (.var 1) (.var 3), .var 0]
      (.call (.user (.plain "hop")) [.var 0, .var 3, .var 2] .nil)))]
  else if q = "n" then
    [([0], .unify (.var 0) (lit 0) .nil),
     ([0], .ex 1 int (.call (.user (.plain "n")) [.var 1]
      (.call (.builtin "int::add") [.var 1, lit 1, .var 0] .nil)))]
  else if q = "size" then [([0, 1], .call (.builtin "set::card") [.var 0, .var 1] .nil)]
  else if q = "both" then [([0, 1], .call .member [.var 1, .var 0] .nil)]
  else []

/-! ### The types -/

theorem conSig_some {g δ : Sym} {τs : List Ty} (h : D.conSig g = some (τs, δ)) :
    τs = [.param α, .param β] ∧ δ = "pair" := by
  have h' : (if g = "pair" then some ([Ty.param α, .param β], "pair") else none) = some (τs, δ) := h
  split at h'
  · cases h'; exact ⟨rfl, rfl⟩
  · cases h'

/-- `node` is an enumeration. -/
theorem node_enum : nodeT.IsEnum D :=
  ⟨"node", [], rfl, fun _ _ h => absurd (conSig_some h).2 (by decide)⟩

/-- `node` and `pair(node, node)` are name-free. -/
theorem nameFree {τ : Ty} (h : τ.HasNames D) : τ ≠ nodeT ∧ τ ≠ pairT := by
  induction h with
  | @arg δ targs τ hm _ ih =>
    refine ⟨fun e => ?_, fun e => ?_⟩
    · simp only [nodeT, Ty.data.injEq] at e
      rw [e.2] at hm; cases hm
    · simp only [pairT, Ty.data.injEq] at e
      rw [e.2] at hm
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hm
      exact ih.1 hm
  | @data δ g τs πs targs τ hc hp _ hm _ ih =>
    obtain ⟨rfl, rfl⟩ := conSig_some hc
    refine ⟨fun e => ?_, fun e => ?_⟩
    · simp only [nodeT, Ty.data.injEq] at e
      exact absurd e.1 (by decide)
    · simp only [pairT, Ty.data.injEq] at e
      cases (hp : some [α, β] = some πs)
      rw [e.2] at ih
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> exact ih.1 rfl
  | _ => exact ⟨fun e => (by cases e), fun e => (by cases e)⟩

/-- `pair(node, node)` is a record type. -/
theorem pair_record : pairT.IsRecord D := by
  refine ⟨"pair", [nodeT, nodeT], rfl, fun g τs h τ hτ => .inr ?_⟩
  obtain ⟨τs₀, πs, hc, hp, _, _, rfl⟩ := h
  obtain ⟨rfl, _⟩ := conSig_some hc
  cases (hp : some [α, β] = some πs)
  have e : τ = nodeT := by
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl <;> rfl
  rw [e]; exact node_enum

theorem node_row : nodeT.IsRow D := ⟨rfl, fun h => (nameFree h).1 rfl, .inr (.inl node_enum)⟩
theorem pair_row : pairT.IsRow D := ⟨rfl, fun h => (nameFree h).2 rfl, .inr (.inr pair_record)⟩

theorem mul_computing {b : Sym} (h : b = "int::add" ∨ b = "int::mul") : D.Computing b := by
  refine ⟨by rcases h with rfl | rfl <;> decide, addSchema, by rcases h with rfl | rfl <;> rfl,
    ⟨(.out, int), by simp [addSchema], rfl⟩, fun e he => ⟨.int, ?_⟩⟩
  simp only [addSchema, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> rfl

/-! ### N53 and N54, accepted -/

theorem reach_cost {q : Sym} (h : PReach cls "cost" q) : q = "cost" ∨ q = "weight" := by
  induction h with
  | refl => exact .inl rfl
  | step _ hc hq ih =>
    rcases ih with rfl | rfl
    · cases List.mem_singleton.1 hc
      rcases hq with rfl | hq
      · exact .inr rfl
      · exact hq.elim
    · cases List.mem_singleton.1 hc
      exact hq.elim

/-- **N53**: `cost` is flat. -/
theorem cost_flat : Flat36 D cls (fun q => if q = "cost" then 1 else 0) "cost" where
  sig := fun q hq => by
    refine ⟨weightSig, by rcases reach_cost hq with rfl | rfl <;> rfl, fun e he => ?_⟩
    simp only [weightSig, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> exact ⟨rfl, fun h => by cases h⟩
  plain := fun q hq c hc => by
    rcases reach_cost hq with rfl | rfl <;> cases List.mem_singleton.1 hc
    · exact ⟨rfl, trivial⟩
    · trivial
  forms := fun q sig hq hs c hc => by
    rcases reach_cost hq with rfl | rfl <;> cases List.mem_singleton.1 hc <;>
      cases (hs : some weightSig = some sig)
    · refine ⟨⟨weightSig, rfl, fun u hu => absurd hu List.not_mem_nil, fun u hu => ?_⟩,
        .inr (.inr ⟨mul_computing (.inr rfl), fun u hu => ?_⟩), trivial⟩
      · have hu' : u ∈ ([.var 0, .var 2] : List Term) := hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu'
        rcases hu' with rfl | rfl <;> exact .inl ⟨_, rfl, List.not_mem_nil⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · exact .inl ⟨_, rfl, List.not_mem_nil⟩
        · exact .inr trivial
        · exact .inl ⟨_, rfl, List.not_mem_nil⟩
    · exact ⟨.inl ⟨0, rfl, List.not_mem_nil⟩, .inr trivial, .inl ⟨1, rfl, List.not_mem_nil⟩,
        .inr trivial, trivial⟩
  rank := fun q hq c hc q' hq' => by
    rcases reach_cost hq with rfl | rfl <;> cases List.mem_singleton.1 hc
    · rcases hq' with rfl | h
      · decide
      · exact h.elim
    · exact hq'.elim
  values := fun q hq => .inl fun c hc q' hq' => by
    rcases reach_cost hq with rfl | rfl <;> cases List.mem_singleton.1 hc
    · rcases hq' with rfl | h
      · decide
      · exact h.elim
    · exact hq'.elim

theorem hop_cls {c : List Var × Goal} (h : c ∈ cls "hop") :
    c = ([0, 1, 2], .call .member [pairV (.var 1) (.var 2), .var 0] .nil) ∨
    c = ([0, 1, 2], .ex 3 nodeT (.call .member [pairV (.var 1) (.var 3), .var 0]
      (.call (.user (.plain "hop")) [.var 0, .var 3, .var 2] .nil))) := by
  have h' : c ∈ [_, _] := h
  simpa using h'

theorem reach_hop {q : Sym} (h : PReach cls "hop" q) : q = "hop" := by
  induction h with
  | refl => rfl
  | step _ hc hq ih =>
    subst ih
    rcases hop_cls hc with rfl | rfl
    · exact hq.elim
    · rcases hq with rfl | hq
      · rfl
      · exact hq.elim

/-- **N54**: `hop` is flat, with a record type at its relation position. -/
theorem hop_flat : Flat36 D cls (fun _ => 0) "hop" where
  sig := fun q hq => by
    cases reach_hop hq
    refine ⟨hopSig, rfl, fun e he => ?_⟩
    simp only [hopSig, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨rfl, fun _ => ⟨pairT, rfl, pair_row⟩⟩
    · exact ⟨rfl, fun h => by cases h⟩
    · exact ⟨rfl, fun h => by cases h⟩
  plain := fun q hq c hc => by
    cases reach_hop hq
    rcases hop_cls hc with rfl | rfl
    · trivial
    · exact ⟨rfl, trivial⟩
  forms := fun q sig hq hs c hc => by
    cases reach_hop hq
    cases (hs : some hopSig = some sig)
    have v : ∀ x : Var, x ≠ 0 → (Term.var x).Simple (relParams hopSig [0, 1, 2]) := fun x hx =>
      .inl ⟨x, rfl, fun h => hx (List.mem_singleton.1 h)⟩
    have mem : ∀ x : Var, x ≠ 0 →
        D.FlatAtom hopSig [0, 1, 2] .member [pairV (.var 1) (.var x), .var 0] := fun x hx =>
      .inr (.inl ⟨rfl, rfl, _, 0, pairT, rfl, List.mem_cons_self,
        .inr ⟨pair_record, .inr ⟨"pair", _, rfl, fun u hu => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · exact v 1 (by decide)
          · exact v x hx⟩⟩⟩)
    rcases hop_cls hc with rfl | rfl
    · exact ⟨mem 2 (by decide), trivial⟩
    · refine ⟨mem 3 (by decide), ⟨hopSig, rfl, fun u hu => ⟨0, by decide, List.mem_singleton.1 hu⟩,
        fun u hu => ?_⟩, trivial⟩
      have hu' : u ∈ ([.var 3, .var 2] : List Term) := hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu'
      rcases hu' with rfl | rfl
      · exact v 3 (by decide)
      · exact v 2 (by decide)
  rank := fun _ _ _ _ _ _ => Nat.le_refl _
  values := fun _ _ => .inr fun q hq _ c hc => by
    cases reach_hop hq
    rcases hop_cls hc with rfl | rfl
    · exact ⟨fun h => h.1 rfl, trivial⟩
    · exact ⟨fun h => h.1 rfl, trivial⟩

/-! ### N52 and N55, rejected -/

/-- **N52**: `n` creates a value in a recursive group. -/
theorem n_not_flat (ρ : Sym → Nat) : ¬ Flat36 D cls ρ "n" := fun F => by
  have hc : ([0], Goal.ex 1 int (.call (.user (.plain "n")) [.var 1]
      (.call (.builtin "int::add") [.var 1, lit 1, .var 0] .nil))) ∈ cls "n" :=
    List.mem_cons_of_mem _ List.mem_cons_self
  rcases F.values "n" .refl with h | h
  · exact Nat.lt_irrefl _ (h _ hc "n" (.inl rfl))
  · exact (h "n" .refl rfl _ hc).1 (mul_computing (.inl rfl))

/-- **N55**: in `size` the relation parameter occurs outside `member`. -/
theorem size_not_flat (ρ : Sym → Nat) : ¬ Flat36 D cls ρ "size" := fun F => by
  have h := (F.forms "size" sizeSig .refl rfl _ List.mem_cons_self).1
  rcases h with ⟨⟨sch, hs, hinp⟩, _⟩ | ⟨hb, _⟩ | ⟨⟨_, sch, hs, _, hbase⟩, _⟩
  · cases (hs : some cardSchema = some sch)
    exact absurd (hinp (.out, int) (by simp [cardSchema])) (by decide)
  · exact absurd hb (by decide)
  · cases (hs : some cardSchema = some sch)
    obtain ⟨b, hb⟩ := hbase _ List.mem_cons_self
    cases hb

/-- **N55**: in `both` the pattern at a record type is a variable. -/
theorem both_not_flat (ρ : Sym → Nat) : ¬ Flat36 D cls ρ "both" := fun F => by
  have h := (F.forms "both" bothSig .refl rfl _ List.mem_cons_self).1
  rcases h with ⟨⟨sch, hs, hinp⟩, _⟩ | ⟨_, _, t, s, τ, e, hrp, hpat⟩ | ⟨⟨hb, _⟩, _⟩
  · cases (hs : some memberSchema = some sch)
    exact absurd (hinp _ List.mem_cons_self) (by decide)
  · cases e
    have hτ : τ = pairT := by
      simp only [RelParam, bothSig, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
        Prod.mk.injEq, List.not_mem_nil, or_false] at hrp
      rcases hrp with ⟨⟨_, h⟩, _⟩ | ⟨⟨h, _⟩, _⟩
      · exact Ty.set.inj h
      · cases h
    subst hτ
    rcases hpat with ⟨⟨b, hb⟩ | ⟨δ, targs, hb, henum⟩, _⟩ | ⟨_, hc | ⟨g, ts, hc, _⟩⟩
    · cases hb
    · cases hb
      cases henum "pair" _ rfl
    · exact hc.elim
    · cases hc
  · exact hb rfl

end RFl

end StreamLog
