/-
StreamLog v0.13, §3.6 and §4.2: **Lemma 7(a), finiteness of the extensions**, for the
GPU-eligible fragment as v0.12 widened it (relation positions, `member`, computing built-ins,
negated calls and aggregates outside recursion).

`ext(p)(V̄)` is finite. The proof follows the sketch of Lemma 7(a). The predicates are taken
in the order of their groups. A clause that calls only predicates of earlier groups has
finitely many solutions for each value of its `+` parameters, whatever its goals are, because
the modes of §2.4 give each variable its value from left to right: from an equation with a
ground side (one value), a call (finitely many rows, by induction), a built-in (finitely many
completions, (B2)) or an aggregate (one value). In a recursive group, which creates no value,
every value of a derived atom lies in a finite domain: the constants of the clauses, the rows
of the earlier groups at the given relations, and the components of the elements of the given
relations.

The negated calls and the aggregates are read in a fixed interpretation throughout, so the
statement holds for the model of each level and hence for the perfect model.
-/
import StreamLog.World12
import StreamLog.Bulk
import StreamLog.Lifting
import StreamLog.Theorem4b
import StreamLog.Theorems13

namespace StreamLog

/-! ### Finite unions and tuples -/

theorem list_union {α β : Type} {R : α → β → Prop} : ∀ (l : List α),
    (∀ a, a ∈ l → ∃ L : List β, ∀ b, R a b → b ∈ L) →
    ∃ L : List β, ∀ a, a ∈ l → ∀ b, R a b → b ∈ L
  | [], _ => ⟨[], fun _ h => absurd h List.not_mem_nil⟩
  | a :: l, h => by
    obtain ⟨L₁, h₁⟩ := h a List.mem_cons_self
    obtain ⟨L₂, h₂⟩ := list_union l (fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))
    refine ⟨L₁ ++ L₂, fun a' ha' b hb => ?_⟩
    rcases List.mem_cons.1 ha' with rfl | ha'
    · exact List.mem_append_left _ (h₁ b hb)
    · exact List.mem_append_right _ (h₂ a' ha' b hb)

/-- One list for finitely many properties, each of which some list has and larger lists keep. -/
theorem directed_list {α β : Type} {R : α → List β → Prop}
    (hR : ∀ a D D', (∀ v, v ∈ D → v ∈ D') → R a D → R a D') : ∀ (l : List α),
    (∀ a, a ∈ l → ∃ D, R a D) → ∃ D, ∀ a, a ∈ l → R a D
  | [], _ => ⟨[], fun _ h => absurd h List.not_mem_nil⟩
  | a :: l, h => by
    obtain ⟨D₁, h₁⟩ := h a List.mem_cons_self
    obtain ⟨D₂, h₂⟩ := directed_list hR l (fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))
    refine ⟨D₁ ++ D₂, fun a' ha' => ?_⟩
    rcases List.mem_cons.1 ha' with rfl | ha'
    · exact hR _ _ _ (fun v hv => List.mem_append_left _ hv) h₁
    · exact hR _ _ _ (fun v hv => List.mem_append_right _ hv) (h₂ a' ha')

/-- The tuples of length `k` over `U`. -/
def tuples {α : Type} (U : List α) : Nat → List (List α)
  | 0 => [[]]
  | k + 1 => U.flatMap fun u => (tuples U k).map (u :: ·)

theorem mem_tuples {α : Type} {U : List α} : ∀ {l : List α}, (∀ x, x ∈ l → x ∈ U) →
    l ∈ tuples U l.length
  | [], _ => by simp [tuples]
  | a :: l, h => by
    simp only [List.length_cons, tuples, List.mem_flatMap, List.mem_map]
    exact ⟨a, h a List.mem_cons_self, l,
      mem_tuples (fun x hx => h x (List.mem_cons_of_mem _ hx)), rfl⟩

/-! ### The subterms of a value -/

mutual
/-- `t` and its subterms. -/
def Term.subs : Term → List Term
  | .var x => [.var x]
  | .const a => [.const a]
  | .con g args => .con g args :: Term.subsL args
  | .name n => [.name n]
  | .setv vs => .setv vs :: Term.subsL vs
def Term.subsL : List Term → List Term
  | [] => []
  | t :: ts => t.subs ++ Term.subsL ts
end

theorem Term.self_mem_subs : ∀ t : Term, t ∈ t.subs
  | .var _ => by simp [Term.subs]
  | .const _ => by simp [Term.subs]
  | .con _ _ => by simp [Term.subs]
  | .name _ => by simp [Term.subs]
  | .setv _ => by simp [Term.subs]

mutual
/-- The value of a variable is a subterm of the value of a term in which it occurs. -/
theorem Term.app_mem_subs {σ : Subst} {x : Var} :
    ∀ (t : Term), x ∈ t.vars → σ.app x ∈ (t.subst σ).subs
  | .var y, h => by
    simp only [Term.vars, List.mem_singleton] at h
    subst h
    exact Term.self_mem_subs _
  | .const _, h => by simp [Term.vars] at h
  | .con _ args, h => by
    simp only [Term.subst, Term.subs]
    exact List.mem_cons_of_mem _ (Term.app_mem_subsL args (by simpa [Term.vars] using h))
  | .name _, h => by simp [Term.vars] at h
  | .setv vs, h => by
    simp only [Term.subst, Term.subs]
    exact List.mem_cons_of_mem _ (Term.app_mem_subsL vs (by simpa [Term.vars] using h))
theorem Term.app_mem_subsL {σ : Subst} {x : Var} :
    ∀ (ts : List Term), x ∈ Term.varsL ts → σ.app x ∈ Term.subsL (Term.substL σ ts)
  | [], h => by simp [Term.varsL] at h
  | t :: ts, h => by
    simp only [Term.varsL, List.mem_append] at h
    simp only [Term.substL, Term.subsL, List.mem_append]
    exact h.imp (Term.app_mem_subs t) (Term.app_mem_subsL ts)
end

theorem Term.mem_subsL {v : Term} : ∀ {ts : List Term}, v ∈ Term.subsL ts →
    ∃ t, t ∈ ts ∧ v ∈ t.subs
  | [], h => by simp [Term.subsL] at h
  | t :: ts, h => by
    simp only [Term.subsL, List.mem_append] at h
    rcases h with h | h
    · exact ⟨t, List.mem_cons_self, h⟩
    · obtain ⟨t', ht', hv⟩ := Term.mem_subsL h
      exact ⟨t', List.mem_cons_of_mem _ ht', hv⟩

/-! ### Finitely many solutions of a goal -/

/-- `σ` gives the ground variables of `Γ` the values `γ`. -/
def Agree (Γ : Ctx) (γ : Var → Term) (σ : Subst) : Prop :=
  ∀ x, Γ.isG x = true → σ.app x = γ x

/-- The substitutions in `S` give the variables of `O` finitely many tuples of values. -/
def Finitely (O : Var → Prop) (S : Subst → Prop) : Prop :=
  ∃ L : List (Var → Term), ∀ σ, S σ → ∃ δ, δ ∈ L ∧ ∀ x, O x → σ.app x = δ x

theorem Agree.unique {Γ : Ctx} {γ : Var → Term} {σ σ₀ : Subst} (h : Agree Γ γ σ)
    (h₀ : Agree Γ γ σ₀) {t : Term} (hg : Γ.gr t) : t.subst σ = t.subst σ₀ :=
  Term.subst_congr t (fun x hx => by rw [h x (hg x hx), h₀ x (hg x hx)])

theorem Agree.uniqueL {Γ : Ctx} {γ : Var → Term} {σ σ₀ : Subst} (h : Agree Γ γ σ)
    (h₀ : Agree Γ γ σ₀) {ts : List Term} (hg : ∀ x, x ∈ Term.varsL ts → Γ.isG x = true) :
    Term.substL σ ts = Term.substL σ₀ ts :=
  Term.substL_congr ts (fun x hx => by rw [h x (hg x hx), h₀ x (hg x hx)])

theorem Finitely.of_unique {O : Var → Prop} {S : Subst → Prop}
    (h : ∀ σ σ₀, S σ → S σ₀ → ∀ x, O x → σ.app x = σ₀.app x) : Finitely O S := by
  by_cases hex : ∃ σ₀, S σ₀
  · obtain ⟨σ₀, h₀⟩ := hex
    exact ⟨[σ₀.app], fun σ hσ => ⟨_, List.mem_cons_self, h σ σ₀ hσ h₀⟩⟩
  · exact ⟨[], fun σ hσ => absurd ⟨σ, hσ⟩ hex⟩

theorem Finitely.mono {O O' : Var → Prop} {S S' : Subst → Prop} (h : Finitely O S)
    (hO : ∀ x, O' x → O x) (hS : ∀ σ, S' σ → S σ) : Finitely O' S' := by
  obtain ⟨L, hL⟩ := h
  exact ⟨L, fun σ hσ => by
    obtain ⟨δ, hδ, hx⟩ := hL σ (hS σ hσ)
    exact ⟨δ, hδ, fun x hO' => hx x (hO x hO')⟩⟩

/-- One goal and the rest: the first gives the variables `xs` finitely many values, and for
each of them the rest has finitely many solutions. -/
theorem Finitely.bind {Γ Γ' : Ctx} {xs : List Var} {γ : Var → Term} {O : Var → Prop}
    {Q R : Subst → Prop} (hΓ : ∀ x, Γ'.isG x = true → Γ.isG x = true ∨ x ∈ xs)
    (h₀ : Finitely (· ∈ xs) (fun σ => Agree Γ γ σ ∧ Q σ))
    (ih : ∀ γ', Finitely O (fun σ => Agree Γ' γ' σ ∧ R σ)) :
    Finitely O (fun σ => Agree Γ γ σ ∧ Q σ ∧ R σ) := by
  obtain ⟨L₀, hL₀⟩ := h₀
  let g : (Var → Term) → (Var → Term) := fun δ x => if x ∈ xs then δ x else γ x
  obtain ⟨L, hL⟩ := list_union
    (R := fun δ (δ' : Var → Term) => δ' ∈ Classical.choose (ih (g δ))) L₀
    (fun δ _ => ⟨_, fun _ h => h⟩)
  refine ⟨L, fun σ ⟨hag, hq, hr⟩ => ?_⟩
  obtain ⟨δ, hδ, hx⟩ := hL₀ σ ⟨hag, hq⟩
  have hag' : Agree Γ' (g δ) σ := by
    intro x hxg
    by_cases hm : x ∈ xs
    · simp only [g, hm, ite_true]; exact hx x hm
    · simp only [g, hm, ite_false]
      exact hag x ((hΓ x hxg).resolve_right hm)
  obtain ⟨δ', hδ', hx'⟩ := Classical.choose_spec (ih (g δ)) σ ⟨hag', hr⟩
  exact ⟨δ', hL δ hδ δ' hδ', hx'⟩

/-- An atom whose `+` arguments are ground and which has finitely many rows for each value of
them gives the variables of its `−` arguments finitely many values. -/
theorem finitely_outs {Γ : Ctx} {γ : Var → Term} {ms : List IO} {ū : List Term}
    {A : List Term → Prop}
    (hin : ∀ x, x ∈ Term.varsL (pick .inp ms ū) → Γ.isG x = true)
    (hA : ∀ vin, ∃ l : List (List Term), ∀ vs, A vs → pick .inp ms vs = vin →
      pick .out ms vs ∈ l) :
    Finitely (· ∈ Term.varsL (pick .out ms ū))
      (fun σ => Agree Γ γ σ ∧ A (Term.substL σ ū)) := by
  classical
  by_cases hex : ∃ σ₀, Agree Γ γ σ₀
  · obtain ⟨σ₀, h₀⟩ := hex
    obtain ⟨l, hl⟩ := hA (pick .inp ms (Term.substL σ₀ ū))
    let f : List Term → Var → Term := fun w =>
      if h : ∃ σ₁, Term.substL σ₁ (pick .out ms ū) = w then (Classical.choose h).app
      else fun x => .var x
    refine ⟨l.map f, fun σ ⟨hag, ha⟩ => ?_⟩
    have hmem := hl _ ha (by
      rw [pick_substL, pick_substL]; exact hag.uniqueL h₀ hin)
    refine ⟨_, List.mem_map_of_mem hmem, fun x hx => ?_⟩
    have h : ∃ σ₁, Term.substL σ₁ (pick .out ms ū) = pick .out ms (Term.substL σ ū) :=
      ⟨σ, (pick_substL _ _ _ _).symm⟩
    have hs := (Classical.choose_spec h).trans (pick_substL _ _ _ _)
    simp only [f, h, dite_true]
    exact (Term.app_eq_of_substL_eq _ hs x hx).symm
  · exact ⟨[], fun σ hσ => absurd ⟨σ, hσ.1⟩ hex⟩

/-! ### The conditions on the goals of a clause -/

/-- Every call of a declared predicate in `G` (negated calls and aggregates aside) satisfies
`p`. -/
def Goal.AllCalls (p : Ref → Prop) : Goal → Prop
  | .nil => True
  | .unify _ _ G => G.AllCalls p
  | .call (.user r) _ G => p r ∧ G.AllCalls p
  | .call (.builtin _) _ G => G.AllCalls p
  | .ex _ _ G => G.AllCalls p
  | .neg _ _ G => G.AllCalls p
  | .agg _ _ _ _ _ G => G.AllCalls p

theorem Goal.AllCalls.mono {p q : Ref → Prop} (h : ∀ r, p r → q r) :
    ∀ {G : Goal}, G.AllCalls p → G.AllCalls q
  | .nil, _ => trivial
  | .unify _ _ G, hG => Goal.AllCalls.mono h (G := G) hG
  | .call (.user _) _ G, hG => ⟨h _ hG.1, Goal.AllCalls.mono h (G := G) hG.2⟩
  | .call (.builtin _) _ G, hG => Goal.AllCalls.mono h (G := G) hG
  | .ex _ _ G, hG => Goal.AllCalls.mono h (G := G) hG
  | .neg _ _ G, hG => Goal.AllCalls.mono h (G := G) hG
  | .agg _ _ _ _ _ G, hG => Goal.AllCalls.mono h (G := G) hG

theorem Goal.AllCalls.and {p q : Ref → Prop} :
    ∀ {G : Goal}, G.AllCalls p → G.AllCalls q → G.AllCalls (fun r => p r ∧ q r)
  | .nil, _, _ => trivial
  | .unify _ _ G, h, h' => Goal.AllCalls.and (G := G) h h'
  | .call (.user _) _ G, h, h' => ⟨⟨h.1, h'.1⟩, Goal.AllCalls.and (G := G) h.2 h'.2⟩
  | .call (.builtin _) _ G, h, h' => Goal.AllCalls.and (G := G) h h'
  | .ex _ _ G, h, h' => Goal.AllCalls.and (G := G) h h'
  | .neg _ _ G, h, h' => Goal.AllCalls.and (G := G) h h'
  | .agg _ _ _ _ _ G, h, h' => Goal.AllCalls.and (G := G) h h'

theorem Goal.AllCalls.of_calls {p : Sym → Prop} :
    ∀ {G : Goal}, (∀ q, G.Calls q → p q) → G.AllCalls (fun r => p r.sym)
  | .nil, _ => trivial
  | .unify _ _ G, h => Goal.AllCalls.of_calls (G := G) h
  | .call (.user _) _ G, h =>
    ⟨h _ (.inl rfl), Goal.AllCalls.of_calls (G := G) (fun q hq => h q (.inr hq))⟩
  | .call (.builtin _) _ G, h => Goal.AllCalls.of_calls (G := G) h
  | .ex _ _ G, h => Goal.AllCalls.of_calls (G := G) h
  | .neg (.user _) _ G, h => Goal.AllCalls.of_calls (G := G) (fun q hq => h q (.inr hq))
  | .neg (.builtin _) _ G, h => Goal.AllCalls.of_calls (G := G) h
  | .agg _ _ _ (.user _) _ G, h => Goal.AllCalls.of_calls (G := G) (fun q hq => h q (.inr hq))
  | .agg _ _ _ (.builtin _) _ G, h => Goal.AllCalls.of_calls (G := G) h

/-- A **simple term** of a flat clause with the relation parameters `rel` (§3.6): a constant,
or a variable that is not a relation parameter. -/
def Term.Simple (rel : List Var) (t : Term) : Prop := (∃ x, t = .var x ∧ x ∉ rel) ∨ t.ConstLike

/-- The goals that **create no value** (§3.6, forms 1 to 4 and 6): equations between simple
terms; calls with relation parameters at the relation positions and simple terms elsewhere;
tests; `member`, or any built-in that reads relation parameters only; negated calls. -/
def Goal.NoCreate (D : Decls) (rel : List Var) : Goal → Prop
  | .nil => True
  | .unify t₁ t₂ G => t₁.Simple rel ∧ t₂.Simple rel ∧ G.NoCreate D rel
  | .call (.user r) ū G =>
      (∀ sig, D.predSig r.sym = some sig →
        (∀ u, u ∈ pick .inp (sig.map Prod.fst) ū → ∃ x, x ∈ rel ∧ u = .var x) ∧
        (∀ u, u ∈ pick .out (sig.map Prod.fst) ū → u.Simple rel)) ∧ G.NoCreate D rel
  | .call (.builtin b) ū G =>
      (∀ sch, D.builtinSig b = some sch → pick .out sch.modes ū = [] ∨
        ∀ u, u ∈ pick .inp sch.modes ū → ∃ x, x ∈ rel ∧ u = .var x) ∧ G.NoCreate D rel
  | .ex _ _ G => G.NoCreate D rel
  | .neg _ _ G => G.NoCreate D rel
  | .agg _ _ _ _ _ _ => False

/-- The relation parameters of a clause head: those at the `+` positions. -/
def relParams (sig : List (IO × Ty)) (ys : List Var) : List Var := pick .inp (sig.map Prod.fst) ys

/-- **GPU eligibility of `root`** (§3.6), as far as finiteness needs it; the definition of the
specification is `Flat36` (`Flat13.lean`), and it implies this one. `ρ` numbers the groups
of the program (§1.9) in an order in which each comes after those it uses.

* `sig`: the reachable predicates are declared, at closed signatures;
* `plain`: a call of a predicate without type parameters is at its only instance;
* `rank`: a clause uses predicates of its own group and of earlier ones;
* `groups`: a group is not recursive, or its clauses create no value. -/
structure FlatFor (D : Decls) (cls : Sym → List (List Var × Goal)) (ρ : Sym → Nat)
    (root : Sym) : Prop where
  sig : ∀ q, PReach cls root q → ∃ sig, D.predSig q = some sig ∧ ∀ e, e ∈ sig → e.2.Closed
  plain : ∀ q, PReach cls root q → ∀ c, c ∈ cls q → c.2.AllCalls (fun r => r.inst = Inst.id)
  rank : ∀ q, PReach cls root q → ∀ c, c ∈ cls q → ∀ q', c.2.Calls q' → ρ q' ≤ ρ q
  groups : ∀ q, PReach cls root q →
    (∀ c, c ∈ cls q → ∀ q', c.2.Calls q' → ρ q' < ρ q) ∨
    (∀ q' sig, PReach cls root q' → ρ q' = ρ q → D.predSig q' = some sig →
      ∀ c, c ∈ cls q' → c.2.NoCreate D (relParams sig c.1))

section Finite

variable {P : Program} {cls : Sym → List (List Var × Goal)} {Δ : NCtx}

/-- At each value of its `+` positions the model has finitely many rows of `r`. -/
def FinAt (P : Program) (cls : Sym → List (List Var × Goal)) (Δ : NCtx) (r : Ref) : Prop :=
  ∀ sig, P.D.predSig r.sym = some sig → ∀ vin, ∃ l : List (List Term), ∀ vs,
    ModelAt P cls Δ r vs → pick .inp (sig.map Prod.fst) vs = vin →
      pick .out (sig.map Prod.fst) vs ∈ l

/-- A call that is derived is an atom of the model. -/
theorem modelAt_of_call {σ σ' : Subst} {r : Ref} {ū : List Term} {c : List Var × Goal}
    (hc : c ∈ cls r.sym) (hlen : c.1.length = ū.length)
    (hpar : ∀ y, Subst.zip c.1 ū y ≠ none → σ'.app y = ((Subst.zip c.1 ū).app y).subst σ)
    (hb : Derives P cls (WVal P Δ) σ' (c.2.tsubst r.inst)) :
    ModelAt P cls Δ r (Term.substL σ ū) := by
  refine .call σ' hc (by rw [hlen, Term.length_substL]) (fun y hy => ?_) hb .nil
  have hz := Subst.zip_substL σ c.1 ū y
  cases h : Subst.zip c.1 ū y with
  | none => rw [hz, h] at hy; exact absurd rfl hy
  | some u =>
    rw [h] at hz
    rw [hpar y (by rw [h]; simp), Subst.app_of_some h, Subst.app_of_some hz, Term.subst_empty]

/-- The parameters of a head as terms. -/
theorem substL_vars (σ : Subst) (ys : List Var) :
    Term.substL σ (ys.map Term.var) = ys.map σ.app := by
  rw [Term.substL_eq_map, List.map_map]
  rfl

/-- An atom of the model comes from a clause whose parameters have its columns as values. -/
theorem modelAt_inv (hok : P.ClausesOk cls) {q : Sym} {sig : List (IO × Ty)}
    (hsig : P.D.predSig q = some sig) {vs : List Term} (h : ModelAt P cls Δ ⟨q, Inst.id⟩ vs) :
    ∃ c σ', c ∈ cls q ∧ PureClauseOk P.D sig c.1 c.2 ∧ c.1.map σ'.app = vs ∧
      Derives P cls (WVal P Δ) σ' c.2 := by
  cases h with
  | @call _ _ _ _ c σ' hc hlen hpar hb _ =>
    have hcok := hok.pred q sig hsig c hc
    refine ⟨c, σ', hc, hcok, ?_, by simpa using hb⟩
    have := params_eq_actuals hlen hcok.linear hpar
    rwa [Term.substL_empty] at this

theorem qparamCtx_isG : ∀ {sig : List (IO × Ty)} {ys : List Var} {y : Var},
    (qparamCtx sig ys).isG y = true → y ∈ relParams sig ys
  | [], ys, y, h => by simp [qparamCtx, Ctx.isG, Ctx.empty] at h
  | _ :: _, [], y, h => by simp [qparamCtx, Ctx.isG, Ctx.empty] at h
  | (m, τ) :: sig, y' :: ys, y, h => by
    by_cases e : y = y'
    · subst e
      cases m with
      | inp => simp [relParams, pick]
      | out => simp [qparamCtx, Ctx.isG, Ctx.ext] at h
    · have h' : (qparamCtx sig ys).isG y = true := by
        simpa [qparamCtx, Ctx.isG, Ctx.ext, e] using h
      have := qparamCtx_isG h'
      unfold relParams at this ⊢
      cases m <;> simp [pick, this]

theorem isG_qparamCtx : ∀ {sig : List (IO × Ty)} {ys : List Var} {y : Var}, ys.Nodup →
    y ∈ relParams sig ys → (qparamCtx sig ys).isG y = true
  | [], ys, y, _, h => by simp [relParams, pick] at h
  | _ :: _, [], y, _, h => by simp [relParams, pick] at h
  | (m, τ) :: sig, y' :: ys, y, hnd, h => by
    have hnd' := List.nodup_cons.1 hnd
    have hrec : y ∈ relParams sig ys → (qparamCtx ((m, τ) :: sig) (y' :: ys)).isG y = true := by
      intro hy
      have hne : y ≠ y' := fun e => hnd'.1 (e ▸ mem_of_mem_pick hy)
      have := isG_qparamCtx hnd'.2 hy
      simpa [qparamCtx, Ctx.isG, Ctx.ext, hne] using this
    cases m with
    | inp =>
      simp only [relParams, List.map_cons, pick, ite_true, List.mem_cons] at h
      rcases h with rfl | h
      · simp [qparamCtx, Ctx.isG, Ctx.ext]
      · exact hrec h
    | out =>
      simp only [relParams, List.map_cons, pick, reduceCtorEq, ite_false] at h
      exact hrec h

theorem outParam_obl : ∀ {sig : List (IO × Ty)} {ys : List Var} {y : Var}, ys.Nodup →
    y ∈ pick .out (sig.map Prod.fst) ys → qparamObl sig ys y ∧ y ∉ relParams sig ys
  | [], ys, y, _, h => by simp [pick] at h
  | _ :: _, [], y, _, h => by simp [pick] at h
  | (m, τ) :: sig, y' :: ys, y, hnd, h => by
    have hnd' := List.nodup_cons.1 hnd
    cases m with
    | inp =>
      simp only [List.map_cons, pick, reduceCtorEq, ite_false] at h
      have ih := outParam_obl hnd'.2 h
      refine ⟨ih.1, ?_⟩
      simp only [relParams, List.map_cons, pick, ite_true, List.mem_cons, not_or]
      exact ⟨fun e => hnd'.1 (e ▸ mem_of_mem_pick h), ih.2⟩
    | out =>
      simp only [List.map_cons, pick, ite_true, List.mem_cons] at h
      simp only [relParams, List.map_cons, pick, reduceCtorEq, ite_false]
      rcases h with rfl | h
      · exact ⟨.inl rfl, fun h' => hnd'.1 (mem_of_mem_pick h')⟩
      · have ih := outParam_obl hnd'.2 h
        exact ⟨.inr ih.1, ih.2⟩

/-- The variables of the `+` arguments of a query are ground. -/
theorem QArgs.inp_ground {D : Decls} {Γ : Ctx} {sig : List (IO × Ty)} {ū : List Term}
    (h : QArgs D NCtx.empty Γ sig ū) :
    ∀ x, x ∈ Term.varsL (pick .inp (sig.map Prod.fst) ū) → Γ.isG x = true := by
  induction h with
  | nil => intro x hx; simp [pick, Term.varsL] at hx
  | @cons m τ sig u ū _ hg _ ih =>
    intro x hx
    cases m with
    | inp =>
      simp only [List.map_cons, pick, ite_true, Term.varsL, List.mem_append] at hx
      rcases hx with hx | hx
      · exact hg rfl x hx
      · exact ih x hx
    | out =>
      simp only [List.map_cons, pick, reduceCtorEq, ite_false] at hx
      exact ih x hx

/-- **A well-moded goal whose calls have finitely many rows at each input has finitely many
solutions** for given values of its ground variables, whatever built-ins and aggregates it
uses: by the mode derivation (§2.4), from left to right. -/
theorem solutions_finite (hB : BuiltinsOk P) {W : Ty → Term → Prop} (hW : W = WVal P Δ)
    {O : VSet} {Γ : Ctx} {G : Goal} (ht : PTyped P.D NCtx.empty O Γ G) :
    (∀ x, O x → Γ x ≠ none) → G.AllCalls (FinAt P cls Δ) → ∀ γ : Var → Term,
      Finitely O (fun σ => Agree Γ γ σ ∧ Derives P cls W σ G) := by
  subst hW
  induction ht with
  | nil hO =>
    intro _ _ γ
    exact ⟨[γ], fun σ hσ => ⟨γ, List.mem_cons_self, fun x hx => hσ.1 x (hO x hx)⟩⟩
  | @unify O Γ t₁ t₂ τ G _ _ _ ih =>
    intro hO hc γ
    have hO' : ∀ x, O x → (Γ.markEq t₁ t₂) x ≠ none := by
      intro x hx
      unfold Ctx.markEq
      split
      · exact fun e => hO x hx (Ctx.mark_eq_none.mp e)
      · exact hO x hx
    have hrest := fun γ' => ih hO' hc γ'
    have key : Finitely O (fun σ => Agree Γ γ σ ∧ t₁.subst σ = t₂.subst σ ∧
        Derives P cls (WVal P Δ) σ G) := by
      by_cases hg : (Γ.grB t₁ || Γ.grB t₂) = true
      · refine Finitely.bind (xs := t₁.vars ++ t₂.vars) (fun x hx => Ctx.isG_markEq_or hx)
          (Finitely.of_unique ?_) hrest
        rintro σ σ₀ ⟨ha, he⟩ ⟨ha₀, he₀⟩ x hx
        have h₁₂ : t₁.subst σ = t₁.subst σ₀ ∧ t₂.subst σ = t₂.subst σ₀ := by
          rcases Bool.or_eq_true_iff.mp hg with h | h
          · have e := ha.unique ha₀ (Ctx.grB_iff.mp h)
            exact ⟨e, by rw [← he, ← he₀, e]⟩
          · have e := ha.unique ha₀ (Ctx.grB_iff.mp h)
            exact ⟨by rw [he, he₀, e], e⟩
        rcases List.mem_append.1 hx with hx | hx
        · exact Term.app_eq_of_subst_eq t₁ h₁₂.1 x hx
        · exact Term.app_eq_of_subst_eq t₂ h₁₂.2 x hx
      · refine Finitely.bind (xs := []) (fun x hx => ?_)
          ⟨[γ], fun σ _ => ⟨γ, List.mem_cons_self, fun x hx => absurd hx List.not_mem_nil⟩⟩ hrest
        unfold Ctx.markEq at hx
        simp only [hg] at hx
        exact .inl hx
    exact key.mono (fun _ h => h) (fun σ ⟨ha, hd⟩ => by
      cases hd with
      | unify he hd => exact ⟨ha, he, hd⟩)
  | @call O Γ Γ₁ p ū G hq _ ih =>
    intro hO hc γ
    obtain ⟨sig, hps, hqa, rfl⟩ := hq
    have hO' : ∀ x, O x → (Γ.mark (Term.varsL (qOuts sig ū))) x ≠ none :=
      fun x hx e => hO x hx (Ctx.mark_eq_none.mp e)
    have hΓ : ∀ x, (Γ.mark (Term.varsL (qOuts sig ū))).isG x = true →
        Γ.isG x = true ∨ x ∈ Term.varsL (pick .out (sig.map Prod.fst) ū) := by
      intro x hx
      rw [← qOuts_eq_pick]
      exact Ctx.isG_mark_or hx
    cases p with
    | builtin b =>
      obtain ⟨sch, hsch, s, hs, rfl⟩ := hps
      have hmodes : (Schema.inst sch s).map Prod.fst = sch.modes := Schema.inst_modes sch s
      have hin := hqa.inp_ground
      rw [hmodes] at hΓ hin
      refine (Finitely.bind (γ := γ) hΓ (finitely_outs (ms := sch.modes)
        (A := fun vs => P.Completes b sch (pick .inp sch.modes vs) (pick .out sch.modes vs)) hin
        (fun vin => ⟨P.completions b vin, fun vs hv e => ?_⟩))
        (fun γ' => ih hO' hc γ')).mono (fun _ h => h) (fun σ ⟨ha, hd⟩ => ?_)
      · subst e
        exact ((hB b sch hsch).complete _ _).2 hv
      · cases hd with
        | builtin hb hcm hd =>
          have hb' : P.D.builtinSig b = some _ := hb
          rw [hsch] at hb'
          cases hb'
          exact ⟨ha, hcm, hd⟩
    | user r =>
      obtain ⟨sig₀, hsig₀, hinst, rfl⟩ := hps
      have hin := hqa.inp_ground
      rw [Schema.inst_modes] at hΓ hin
      refine (Finitely.bind (γ := γ) hΓ (finitely_outs (ms := sig₀.map Prod.fst)
        (A := ModelAt P cls Δ r) hin (hc.1 sig₀ hsig₀))
        (fun γ' => ih hO' hc.2 γ')).mono (fun _ h => h) (fun σ ⟨ha, hd⟩ => ?_)
      cases hd with
      | call σ' hcl hlen hpar hb hd => exact ⟨ha, modelAt_of_call hcl hlen hpar hb, hd⟩
  | @ex O Γ x τ G hx _ ih =>
    intro hO hc γ
    have hO' : ∀ y, (O y ∨ y = x) → (Γ.ext x τ .u) y ≠ none := by
      intro y hy
      by_cases hyx : y = x
      · simp [Ctx.ext, hyx]
      · rcases hy with hy | hy
        · simpa [Ctx.ext, hyx] using hO y hy
        · exact absurd hy hyx
    obtain ⟨L, hL⟩ := ih hO' hc γ
    refine ⟨L, fun σ ⟨ha, hd⟩ => ?_⟩
    cases hd with
    | ex v hv hd =>
      have hag : Agree (Γ.ext x τ .u) γ (σ.upd x v) := by
        intro y hy
        by_cases hyx : y = x
        · subst hyx; simp [Ctx.isG, Ctx.ext] at hy
        · rw [Subst.app_upd_ne _ hyx]
          exact ha y (by simpa [Ctx.isG, Ctx.ext, hyx] using hy)
      obtain ⟨δ, hδ, hxδ⟩ := hL _ ⟨hag, hd⟩
      refine ⟨δ, hδ, fun y hy => ?_⟩
      have hyx : y ≠ x := fun e => hO y hy (e ▸ hx)
      rw [← hxδ y (.inl hy), Subst.app_upd_ne _ hyx]
  | @neg O Γ Γ₁ p ū G _ _ _ ih =>
    intro hO hc γ
    exact (ih hO hc γ).mono (fun _ h => h) (fun σ ⟨ha, hd⟩ => by
      cases hd with
      | neg _ hd => exact ⟨ha, hd⟩)
  | @agg O Γ Γ₁ k d zs p ū G τ _ _ _ hgr _ _ _ _ ih =>
    intro hO hc γ
    have hO' : ∀ x, O x → (Γ.mark d.vars) x ≠ none :=
      fun x hx e => hO x hx (Ctx.mark_eq_none.mp e)
    refine (Finitely.bind (γ := γ) (xs := d.vars) (Q := fun σ => P.AggHolds σ k d zs p ū)
      (fun x hx => Ctx.isG_mark_or hx) (Finitely.of_unique ?_)
      (fun γ' => ih hO' hc γ')).mono (fun _ h => h) (fun σ ⟨ha, hd⟩ => by
        cases hd with
        | agg hag hd => exact ⟨ha, hag, hd⟩)
    rintro σ σ₀ ⟨ha, _, S, hcS, hv⟩ ⟨ha₀, _, S₀, hcS₀, hv₀⟩ x hx
    have e : Term.substL (σ.eraseL (zs.map Prod.fst)) ū =
        Term.substL (σ₀.eraseL (zs.map Prod.fst)) ū := by
      refine Term.substL_congr ū (fun y hy => ?_)
      by_cases hyz : y ∈ zs.map Prod.fst
      · simp [Subst.app, Subst.eraseL_mem hyz]
      · have e₁ := ha y (hgr y hy hyz)
        have e₂ := ha₀ y (hgr y hy hyz)
        simp only [Subst.app, Subst.eraseL_not_mem hyz] at e₁ e₂ ⊢
        rw [e₁, e₂]
    rw [e, hcS₀] at hcS
    cases hcS
    rw [hv₀] at hv
    exact Term.app_eq_of_subst_eq d (Option.some.inj hv).symm x hx

/-- **A predicate whose clauses call finite predicates is finite** at each value of its `+`
positions: the case of a group that is not recursive. -/
theorem finAt_of_calls (hok : P.ClausesOk cls) (hB : BuiltinsOk P) {q : Sym}
    (h : ∀ c, c ∈ cls q → c.2.AllCalls (FinAt P cls Δ)) : FinAt P cls Δ ⟨q, Inst.id⟩ := by
  classical
  intro sig hsig vin
  have hcl : ∀ c, c ∈ cls q → ∃ L : List (List Term), ∀ w, (∃ σ',
      Derives P cls (WVal P Δ) σ' c.2 ∧ pick .inp (sig.map Prod.fst) (c.1.map σ'.app) = vin ∧
        w = pick .out (sig.map Prod.fst) (c.1.map σ'.app)) → w ∈ L := by
    intro c hc
    have hcok := hok.pred q sig hsig c hc
    -- the values of the `+` parameters are given by `vin`
    have hγ : ∃ γ : Var → Term, ∀ σ' : Subst,
        pick .inp (sig.map Prod.fst) (c.1.map σ'.app) = vin →
          Agree (qparamCtx sig c.1) γ σ' := by
      by_cases hex : ∃ σ₀ : Subst, pick .inp (sig.map Prod.fst) (c.1.map σ₀.app) = vin
      · obtain ⟨σ₀, h₀⟩ := hex
        refine ⟨σ₀.app, fun σ' h' x hx => ?_⟩
        rw [← h₀, pick_map, pick_map] at h'
        exact List.map_inj_left.1 h' x (qparamCtx_isG hx)
      · exact ⟨fun x => .var x, fun σ' h' => absurd ⟨σ', h'⟩ hex⟩
    obtain ⟨γ, hγ⟩ := hγ
    obtain ⟨L, hL⟩ := solutions_finite hB rfl hcok.typed (qparamObl_dom _ c.1) (h c hc) γ
    refine ⟨L.map (fun δ => (pick .out (sig.map Prod.fst) c.1).map δ), ?_⟩
    rintro w ⟨σ', hd, hin, rfl⟩
    obtain ⟨δ, hδ, hx⟩ := hL σ' ⟨hγ σ' hin, hd⟩
    refine List.mem_map.2 ⟨δ, hδ, ?_⟩
    rw [pick_map]
    exact List.map_congr_left (fun y hy => (hx y (outParam_obl hcok.linear hy).1).symm)
  obtain ⟨L, hL⟩ := list_union (cls q) hcl
  refine ⟨L, fun vs hvs hin => ?_⟩
  obtain ⟨c, σ', hc, _, rfl, hd⟩ := modelAt_inv hok hsig hvs
  exact hL c hc _ ⟨σ', hd, hin, rfl⟩

/-! ### The domain of a recursive group -/

/-- The finite set `D` holds what a goal of a clause of the group `n` can take from outside
the group when the relation parameters are in `U`: its constants, the rows of the earlier
groups, and the parts of the completions of its built-ins. -/
def Goal.Covered (P : Program) (cls : Sym → List (List Var × Goal)) (Δ : NCtx) (ρ : Sym → Nat)
    (n : Nat) (U D : List Term) : Goal → Prop
  | .nil => True
  | .unify t₁ t₂ G => (t₁.ConstLike → t₁ ∈ D) ∧ (t₂.ConstLike → t₂ ∈ D) ∧
      G.Covered P cls Δ ρ n U D
  | .call (.user r) ū G => (∀ sig, P.D.predSig r.sym = some sig → ρ r.sym < n → ∀ vs,
      ModelAt P cls Δ r vs →
      pick .inp (sig.map Prod.fst) vs ∈ tuples U (pick .inp (sig.map Prod.fst) ū).length →
      ∀ w, w ∈ pick .out (sig.map Prod.fst) vs → w ∈ D) ∧ G.Covered P cls Δ ρ n U D
  | .call (.builtin b) ū G => (∀ sch, P.D.builtinSig b = some sch →
      ∀ vin, vin ∈ tuples U (pick .inp sch.modes ū).length → ∀ wout, wout ∈ P.completions b vin →
      ∀ v, v ∈ Term.subsL wout → v ∈ D) ∧ G.Covered P cls Δ ρ n U D
  | .ex _ _ G => G.Covered P cls Δ ρ n U D
  | .neg _ _ G => G.Covered P cls Δ ρ n U D
  | .agg _ _ _ _ _ G => G.Covered P cls Δ ρ n U D

theorem Goal.Covered.mono {ρ : Sym → Nat} {n : Nat} {U D D' : List Term}
    (h : ∀ v, v ∈ D → v ∈ D') :
    ∀ {G : Goal}, G.Covered P cls Δ ρ n U D → G.Covered P cls Δ ρ n U D'
  | .nil, _ => trivial
  | .unify _ _ G, hG => ⟨fun a => h _ (hG.1 a), fun a => h _ (hG.2.1 a),
      Goal.Covered.mono h (G := G) hG.2.2⟩
  | .call (.user _) _ G, hG => ⟨fun a b c d e f w hw => h _ (hG.1 a b c d e f w hw),
      Goal.Covered.mono h (G := G) hG.2⟩
  | .call (.builtin _) _ G, hG => ⟨fun a b c d e f w hw => h _ (hG.1 a b c d e f w hw),
      Goal.Covered.mono h (G := G) hG.2⟩
  | .ex _ _ G, hG => Goal.Covered.mono h (G := G) hG
  | .neg _ _ G, hG => Goal.Covered.mono h (G := G) hG
  | .agg _ _ _ _ _ G, hG => Goal.Covered.mono h (G := G) hG

theorem covered_exists {ρ : Sym → Nat} {n : Nat} {U : List Term} :
    ∀ {G : Goal}, G.AllCalls (fun r => ρ r.sym < n → FinAt P cls Δ r) →
      ∃ D, G.Covered P cls Δ ρ n U D
  | .nil, _ => ⟨[], trivial⟩
  | .unify t₁ t₂ G, h => by
    obtain ⟨D, hD⟩ := covered_exists (G := G) h
    exact ⟨t₁ :: t₂ :: D, fun _ => by simp, fun _ => by simp,
      hD.mono (fun v hv => by simp [hv])⟩
  | .call (.user r) ū G, h => by
    obtain ⟨D, hD⟩ := covered_exists (G := G) h.2
    have : ∃ D' : List Term, ∀ sig, P.D.predSig r.sym = some sig → ρ r.sym < n → ∀ vs,
        ModelAt P cls Δ r vs →
        pick .inp (sig.map Prod.fst) vs ∈ tuples U (pick .inp (sig.map Prod.fst) ū).length →
        ∀ w, w ∈ pick .out (sig.map Prod.fst) vs → w ∈ D' := by
      by_cases hr : ρ r.sym < n
      · cases hs : P.D.predSig r.sym with
        | none => exact ⟨[], fun _ e => by cases e⟩
        | some sig =>
          obtain ⟨D', hD'⟩ := list_union (R := fun vin w => ∃ vs, ModelAt P cls Δ r vs ∧
              pick .inp (sig.map Prod.fst) vs = vin ∧ w ∈ pick .out (sig.map Prod.fst) vs)
            (tuples U (pick .inp (sig.map Prod.fst) ū).length) (fun vin _ => by
              obtain ⟨l, hl⟩ := h.1 hr sig hs vin
              exact ⟨l.flatten, fun w ⟨vs, hm, hi, hw⟩ =>
                List.mem_flatten.2 ⟨_, hl vs hm hi, hw⟩⟩)
          refine ⟨D', fun sig' e _ vs hm hi w hw => ?_⟩
          cases e
          exact hD' _ hi w ⟨vs, hm, rfl, hw⟩
      · exact ⟨[], fun _ _ h => absurd h hr⟩
    obtain ⟨D', hD'⟩ := this
    exact ⟨D' ++ D, fun a b c d e f w hw => List.mem_append_left _ (hD' a b c d e f w hw),
      hD.mono (fun v hv => List.mem_append_right _ hv)⟩
  | .call (.builtin b) ū G, h => by
    obtain ⟨D, hD⟩ := covered_exists (G := G) h
    have : ∃ D' : List Term, ∀ sch, P.D.builtinSig b = some sch →
        ∀ vin, vin ∈ tuples U (pick .inp sch.modes ū).length →
        ∀ wout, wout ∈ P.completions b vin → ∀ v, v ∈ Term.subsL wout → v ∈ D' := by
      cases hs : P.D.builtinSig b with
      | none => exact ⟨[], fun _ e => by cases e⟩
      | some sch =>
        refine ⟨(tuples U (pick .inp sch.modes ū).length).flatMap fun vin =>
          (P.completions b vin).flatMap Term.subsL, fun sch' e vin hvin wout hw v hv => ?_⟩
        cases e
        exact List.mem_flatMap.2 ⟨vin, hvin, List.mem_flatMap.2 ⟨wout, hw, hv⟩⟩
    obtain ⟨D', hD'⟩ := this
    exact ⟨D' ++ D, fun a b c d e f w hw => List.mem_append_left _ (hD' a b c d e f w hw),
      hD.mono (fun v hv => List.mem_append_right _ hv)⟩
  | .ex _ _ G, h => covered_exists (G := G) h
  | .neg _ _ G, h => covered_exists (G := G) h
  | .agg _ _ _ _ _ G, h => covered_exists (G := G) h

theorem mem_pick_map {α β : Type} {f : α → β} {m : IO} {ms : List IO} {as : List α} {a : α}
    (h : a ∈ pick m ms as) : f a ∈ pick m ms (as.map f) := by
  rw [pick_map]
  exact List.mem_map_of_mem h

/-- **In a group that creates no value every value lies in the finite domain `D`** (§3.6,
*Why the extensions are finite*): by induction on the derivation, following the modes. The
relation parameters `rel` have their values in `U`; every other variable that is ground, and
so every obligation, has its value in `D`. -/
theorem domain_of_derives (hok : P.ClausesOk cls) (hB : BuiltinsOk P) {ρ : Sym → Nat}
    {root : Sym} (F : FlatFor P.D cls ρ root) {n : Nat} {U D : List Term}
    (hnc : ∀ q sig, PReach cls root q → ρ q = n → P.D.predSig q = some sig →
      ∀ c, c ∈ cls q → c.2.NoCreate P.D (relParams sig c.1))
    (hcov : ∀ q, PReach cls root q → ρ q = n → ∀ c, c ∈ cls q →
      c.2.Covered P cls Δ ρ n U D) {W : Ty → Term → Prop} (hW : W = WVal P Δ) :
    ∀ {σ : Subst} {G : Goal}, Derives P cls W σ G → ∀ {O : VSet} {Γ : Ctx} {rel : List Var},
      PTyped P.D NCtx.empty O Γ G → G.NoCreate P.D rel → G.Covered P cls Δ ρ n U D →
      G.AllCalls (fun r => r.inst = Inst.id ∧ PReach cls root r.sym ∧ ρ r.sym ≤ n) →
      (∀ x, x ∈ rel → Γ.isG x = true) → (∀ x, x ∈ rel → σ.app x ∈ U) →
      (∀ x, Γ.isG x = true → x ∉ rel → σ.app x ∈ D) → (∀ x, O x → Γ x ≠ none) →
      ∀ x, O x → x ∉ rel → σ.app x ∈ D := by
  subst hW
  -- the value of a ground simple term is in `D`, and a simple term with a value in `D` gives
  -- its variable a value in `D`
  have simple_val : ∀ {σ : Subst} {Γ : Ctx} {rel : List Var} {t : Term}, t.Simple rel →
      (t.ConstLike → t ∈ D) → (∀ x, Γ.isG x = true → x ∉ rel → σ.app x ∈ D) → Γ.gr t →
      t.subst σ ∈ D := by
    intro σ Γ rel t hs hc hg hgr
    rcases hs with ⟨x, rfl, hx⟩ | hs
    · exact hg x (hgr x (by simp [Term.vars])) hx
    · rw [hs.subst σ]; exact hc hs
  have simple_var : ∀ {σ : Subst} {rel : List Var} {t : Term}, t.Simple rel →
      t.subst σ ∈ D → ∀ x, x ∈ t.vars → σ.app x ∈ D := by
    intro σ rel t hs ht x hx
    rcases hs with ⟨y, rfl, _⟩ | hs
    · simp only [Term.vars, List.mem_singleton] at hx
      subst hx
      exact ht
    · rw [hs.vars_nil] at hx; cases hx
  intro σ G h
  induction h with
  | nil =>
    intro O Γ rel ht _ _ _ _ _ hg _ x hx hxr
    cases ht with
    | nil hO => exact hg x (hO x hx) hxr
  | @unify σ t₁ t₂ G heq _ ih =>
    intro O Γ rel ht hn hc hcl hrel hU hg hO
    cases ht with
    | unify _ _ ht' =>
      refine ih ht' hn.2.2 hc.2.2 hcl (fun x hx => ?_) hU (fun x hx hxr => ?_) (fun x hx => ?_)
      · unfold Ctx.markEq
        split
        · exact Ctx.isG_mark.2 (.inl (hrel x hx))
        · exact hrel x hx
      · unfold Ctx.markEq at hx
        by_cases hgr : (Γ.grB t₁ || Γ.grB t₂) = true
        · simp only [hgr, ite_true] at hx
          rcases Ctx.isG_mark_or hx with hx | hx
          · exact hg x hx hxr
          · have h₁ : t₁.subst σ ∈ D := by
              rcases Bool.or_eq_true_iff.mp hgr with h | h
              · exact simple_val hn.1 hc.1 hg (Ctx.grB_iff.mp h)
              · rw [heq]; exact simple_val hn.2.1 hc.2.1 hg (Ctx.grB_iff.mp h)
            rcases List.mem_append.1 hx with hx | hx
            · exact simple_var hn.1 h₁ x hx
            · exact simple_var hn.2.1 (by rw [← heq]; exact h₁) x hx
        · simp only [hgr] at hx
          exact hg x hx hxr
      · unfold Ctx.markEq
        split
        · exact fun e => hO x hx (Ctx.mark_eq_none.mp e)
        · exact hO x hx
  | @ex σ x τ G v _ _ ih =>
    intro O Γ rel ht hn hc hcl hrel hU hg hO y hy hyr
    cases ht with
    | ex hx ht' =>
      have hxr : ∀ z, z ∈ rel → z ≠ x := by
        rintro z hz rfl
        have := hrel z hz
        simp [Ctx.isG, hx] at this
      have hyx : y ≠ x := fun e => hO y hy (e ▸ hx)
      have := ih (rel := rel) ht' hn hc hcl
        (fun z hz => by simpa [Ctx.isG, Ctx.ext, hxr z hz] using hrel z hz)
        (fun z hz => by rw [Subst.app_upd_ne _ (hxr z hz)]; exact hU z hz)
        (fun z hz hzr => by
          by_cases hzx : z = x
          · subst hzx; simp [Ctx.isG, Ctx.ext] at hz
          · rw [Subst.app_upd_ne _ hzx]
            exact hg z (by simpa [Ctx.isG, Ctx.ext, hzx] using hz) hzr)
        (fun z hz => by
          by_cases hzx : z = x
          · simp [Ctx.ext, hzx]
          · rcases hz with hz | hz
            · simpa [Ctx.ext, hzx] using hO z hz
            · exact absurd hz hzx) y (.inl hy) hyr
      rwa [Subst.app_upd_ne _ hyx] at this
  | @builtin σ b ū G sch hb hcm _ ih =>
    intro O Γ rel ht hn hc hcl hrel hU hg hO
    cases ht with
    | call hq ht' =>
      obtain ⟨sig, ⟨sch', hsch', s, hs, rfl⟩, hqa, rfl⟩ := hq
      have hb' : P.D.builtinSig b = some sch := hb
      rw [hb'] at hsch'
      cases hsch'
      refine ih ht' hn.2 hc.2 hcl (fun x hx => Ctx.isG_mark.2 (.inl (hrel x hx))) hU
        (fun x hx hxr => ?_) (fun x hx e => hO x hx (Ctx.mark_eq_none.mp e))
      rcases Ctx.isG_mark_or hx with hx | hx
      · exact hg x hx hxr
      · rw [qOuts_eq_pick, Schema.inst_modes] at hx
        have hx' : x ∈ Term.varsL (pick .out sch.modes ū) := hx
        rcases hn.1 sch hb' with e | hrp
        · rw [e] at hx'; simp [Term.varsL] at hx'
        · have hin : pick .inp sch.modes (Term.substL σ ū) ∈
              tuples U (pick .inp sch.modes ū).length := by
            rw [pick_substL]
            have := mem_tuples (U := U) (l := Term.substL σ (pick .inp sch.modes ū)) (by
              intro v hv
              rw [Term.substL_eq_map] at hv
              obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
              obtain ⟨z, hz, rfl⟩ := hrp u hu
              exact hU z hz)
            rwa [Term.length_substL] at this
          refine hc.1 sch hb' _ hin _ (((hB b sch hb').complete _ _).2 hcm) _ ?_
          rw [pick_substL]
          exact Term.app_mem_subsL _ hx'
  | @call σ p ū G c σ' hc₀ hlen hpar hbody _ ihb ihg =>
    intro O Γ rel ht hn hc hcl hrel hU hg hO
    cases ht with
    | call hq ht' =>
      obtain ⟨sig, ⟨sig₀, hsig₀, hinst, rfl⟩, hqa, rfl⟩ := hq
      have hcok := hok.pred p.sym sig₀ hsig₀ c hc₀
      have hbt : c.2.tsubst p.inst = c.2 := by rw [hcl.1.1]; exact Goal.tsubst_id _
      have hvals := params_eq_actuals hlen hcok.linear hpar
      have hact := hn.1 sig₀ hsig₀
      -- the relation arguments are in `U`
      have hinU : ∀ v, v ∈ pick .inp (sig₀.map Prod.fst) (Term.substL σ ū) → v ∈ U := by
        intro v hv
        rw [pick_substL, Term.substL_eq_map] at hv
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
        obtain ⟨z, hz, rfl⟩ := hact.1 u hu
        exact hU z hz
      -- the other columns are in `D`
      have houtD : ∀ v, v ∈ pick .out (sig₀.map Prod.fst) (Term.substL σ ū) → v ∈ D := by
        by_cases hlt : ρ p.sym < n
        · refine hc.1 sig₀ hsig₀ hlt _ (modelAt_of_call hc₀ hlen hpar hbody) ?_
          have := mem_tuples hinU
          rwa [pick_substL, Term.length_substL, ← pick_substL] at this
        · have hn' : ρ p.sym = n := by have := hcl.1.2.2; omega
          have hreach := hcl.1.2.1
          rw [hbt] at ihb
          have hbd := ihb hcok.typed (hnc p.sym sig₀ hreach hn' hsig₀ c hc₀)
            (hcov p.sym hreach hn' c hc₀)
            ((F.plain p.sym hreach c hc₀).and (Goal.AllCalls.of_calls (p := fun s => PReach cls root s ∧ ρ s ≤ n) (fun q' hq' =>
              ⟨PReach.step hreach hc₀ hq', hn' ▸ F.rank p.sym hreach c hc₀ q' hq'⟩)))
            (fun x hx => isG_qparamCtx hcok.linear hx)
            (fun x hx => hinU _ (by rw [← hvals]; exact mem_pick_map hx))
            (fun x hx hxr => absurd (qparamCtx_isG hx) hxr) (qparamObl_dom _ c.1)
          intro v hv
          rw [← hvals, pick_map] at hv
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
          have := outParam_obl hcok.linear hy
          exact hbd y this.1 this.2
      refine ihg ht' hn.2 hc.2 hcl.2 (fun x hx => Ctx.isG_mark.2 (.inl (hrel x hx))) hU
        (fun x hx hxr => ?_) (fun x hx e => hO x hx (Ctx.mark_eq_none.mp e))
      rcases Ctx.isG_mark_or hx with hx | hx
      · exact hg x hx hxr
      · rw [qOuts_eq_pick, Schema.inst_modes] at hx
        obtain ⟨u, hu, hxu⟩ := Term.mem_varsL.1 hx
        refine simple_var (hact.2 u hu) (houtD _ ?_) x hxu
        rw [pick_substL, Term.substL_eq_map]
        exact List.mem_map_of_mem hu
  | @neg σ q ū G _ _ ih =>
    intro O Γ rel ht hn hc hcl hrel hU hg hO
    cases ht with
    | neg _ _ ht' => exact ih ht' hn hc hcl hrel hU hg hO
  | agg _ _ _ => intro _ _ _ _ hn; exact hn.elim

/-- **A group that creates no value is finite** at each value of its relation positions. -/
theorem finAt_of_domain (hok : P.ClausesOk cls) (hB : BuiltinsOk P)
    (hfp : ∃ l : List Sym, ∀ q, cls q ≠ [] → q ∈ l) {ρ : Sym → Nat} {root : Sym}
    (F : FlatFor P.D cls ρ root) {q : Sym} (hq : PReach cls root q)
    (hnc : ∀ q' sig, PReach cls root q' → ρ q' = ρ q → P.D.predSig q' = some sig →
      ∀ c, c ∈ cls q' → c.2.NoCreate P.D (relParams sig c.1))
    (hlow : ∀ q', PReach cls root q' → ρ q' < ρ q → FinAt P cls Δ ⟨q', Inst.id⟩) :
    FinAt P cls Δ ⟨q, Inst.id⟩ := by
  classical
  intro sig hsig vin
  obtain ⟨l, hl⟩ := hfp
  -- the finite domain of the group
  have hD : ∃ D, ∀ q', PReach cls root q' → ρ q' = ρ q → ∀ c, c ∈ cls q' →
      c.2.Covered P cls Δ ρ (ρ q) vin D := by
    have h₁ : ∀ q', PReach cls root q' → ρ q' = ρ q → ∀ c, c ∈ cls q' →
        ∃ D, c.2.Covered P cls Δ ρ (ρ q) vin D := by
      intro q' hq' _ c hc
      refine covered_exists (((F.plain q' hq' c hc).and (Goal.AllCalls.of_calls
        (fun q'' hq'' => PReach.step hq' hc hq''))).mono ?_)
      rintro ⟨s, i⟩ ⟨hi, hr⟩ hlt
      cases hi
      exact hlow s hr hlt
    have h₂ : ∀ q', q' ∈ l → ∃ D, PReach cls root q' → ρ q' = ρ q → ∀ c, c ∈ cls q' →
        c.2.Covered P cls Δ ρ (ρ q) vin D := by
      intro q' _
      by_cases hr : PReach cls root q' ∧ ρ q' = ρ q
      · obtain ⟨D, hD⟩ := directed_list (R := fun c D => c.2.Covered P cls Δ ρ (ρ q) vin D)
          (fun _ _ _ h hR => hR.mono h) (cls q') (h₁ q' hr.1 hr.2)
        exact ⟨D, fun _ _ => hD⟩
      · exact ⟨[], fun a b => absurd ⟨a, b⟩ hr⟩
    obtain ⟨D, hD⟩ := directed_list (R := fun q' D => PReach cls root q' → ρ q' = ρ q →
        ∀ c, c ∈ cls q' → c.2.Covered P cls Δ ρ (ρ q) vin D)
      (fun _ _ _ h hR a b c hc => (hR a b c hc).mono h) l h₂
    exact ⟨D, fun q' hq' he c hc => hD q' (hl q' (List.ne_nil_of_mem hc)) hq' he c hc⟩
  obtain ⟨D, hD⟩ := hD
  obtain ⟨L, hL⟩ := list_union (R := fun (c : List Var × Goal) (w : List Term) =>
      w.length = (pick .out (sig.map Prod.fst) c.1).length ∧ ∀ v, v ∈ w → v ∈ D) (cls q)
    (fun c _ => ⟨tuples D (pick .out (sig.map Prod.fst) c.1).length, fun w hw => by
      rw [← hw.1]; exact mem_tuples hw.2⟩)
  refine ⟨L, fun vs hvs hin => ?_⟩
  obtain ⟨c, σ', hc, hcok, rfl, hd⟩ := modelAt_inv hok hsig hvs
  refine hL c hc _ ⟨by rw [pick_map, List.length_map], fun v hv => ?_⟩
  have hbd := domain_of_derives hok hB F hnc hD rfl hd hcok.typed (hnc q sig hq rfl hsig c hc)
    (hD q hq rfl c hc)
    ((F.plain q hq c hc).and (Goal.AllCalls.of_calls (p := fun s => PReach cls root s ∧ ρ s ≤ ρ q) (fun q' hq' =>
      ⟨PReach.step hq hc hq', F.rank q hq c hc q' hq'⟩)))
    (fun x hx => isG_qparamCtx hcok.linear hx)
    (fun x hx => by rw [← hin]; exact mem_pick_map hx)
    (fun x hx hxr => absurd (qparamCtx_isG hx) hxr) (qparamObl_dom _ c.1)
  rw [pick_map] at hv
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
  have := outParam_obl hcok.linear hy
  exact hbd y this.1 this.2

/-- **Lemma 7(a) (finiteness)**, for the model whose negated calls and aggregates are read in a
given interpretation: every predicate reachable from an eligible one has finitely many rows at
each value of its relation positions. By induction along the groups. -/
theorem flat_finite (hok : P.ClausesOk cls) (hB : BuiltinsOk P)
    (hfp : ∃ l : List Sym, ∀ q, cls q ≠ [] → q ∈ l) {ρ : Sym → Nat} {root : Sym}
    (F : FlatFor P.D cls ρ root) :
    ∀ n q, ρ q = n → PReach cls root q → FinAt P cls Δ ⟨q, Inst.id⟩ := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro q hn hq
  subst hn
  rcases F.groups q hq with hstrict | hnc
  · refine finAt_of_calls hok hB (fun c hc => ((F.plain q hq c hc).and
      (Goal.AllCalls.of_calls (p := fun s => PReach cls root s ∧ ρ s < ρ q)
        (fun q' hq' => ⟨PReach.step hq hc hq', hstrict c hc q' hq'⟩))).mono
        ?_)
    rintro ⟨s, i⟩ ⟨hi, hr, hlt⟩
    cases hi
    exact ih _ hlt s rfl hr
  · exact finAt_of_domain hok hB hfp F hq hnc (fun q' hr hlt => ih _ hlt q' rfl hr)

end Finite

/-! ### The eligible predicates of v0.11 -/

theorem pick_eq_nil {α : Type} {m : IO} : ∀ {ms : List IO} (as : List α),
    (∀ m', m' ∈ ms → m' ≠ m) → pick m ms as = []
  | [], as, _ => by cases as <;> rfl
  | _ :: _, [], _ => rfl
  | m' :: ms, a :: as, h => by
    simp only [pick, h m' List.mem_cons_self, ite_false]
    exact pick_eq_nil as (fun m'' hm => h m'' (List.mem_cons_of_mem _ hm))

theorem Goal.noCreate_of_v11 {D : Decls} : ∀ {G : Goal}, G.Positive →
    (∀ t, G.Terms t → (∃ x, t = .var x) ∨ t.ConstLike) →
    (∀ b, G.Builtins b → ∃ sch, D.builtinSig b = some sch ∧ ∀ e, e ∈ sch → e.1 = .inp) →
    (∀ q, G.Calls q → ∃ sig, D.predSig q = some sig ∧ ∀ e, e ∈ sig → e.1 = .out) →
    G.NoCreate D []
  | .nil, _, _, _, _ => trivial
  | .unify t₁ t₂ G, hp, ht, hb, hc =>
    have simple : ∀ t : Term, (∃ x, t = .var x) ∨ t.ConstLike → t.Simple [] := fun _ h =>
      h.imp (fun ⟨x, e⟩ => ⟨x, e, List.not_mem_nil⟩) id
    ⟨simple _ (ht _ (.inl rfl)), simple _ (ht _ (.inr (.inl rfl))),
      Goal.noCreate_of_v11 (G := G) hp (fun t h => ht t (.inr (.inr h))) hb hc⟩
  | .call (.user r) ū G, hp, ht, hb, hc => by
    refine ⟨fun sig hs => ?_, Goal.noCreate_of_v11 (G := G) hp (fun t h => ht t (.inr h)) hb
      (fun q h => hc q (.inr h))⟩
    obtain ⟨sig', hs', hout⟩ := hc r.sym (.inl rfl)
    rw [hs] at hs'
    cases hs'
    refine ⟨fun u hu => ?_, fun u hu => ?_⟩
    · rw [pick_eq_nil ū (fun m' hm => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
        rw [hout e he]; decide)] at hu
      cases hu
    · exact (ht u (.inl (mem_of_mem_pick hu))).imp (fun ⟨x, e⟩ => ⟨x, e, List.not_mem_nil⟩) id
  | .call (.builtin b) ū G, hp, ht, hb, hc => by
    refine ⟨fun sch hs => .inl ?_, Goal.noCreate_of_v11 (G := G) hp (fun t h => ht t (.inr h))
      (fun b' h => hb b' (.inr h)) hc⟩
    obtain ⟨sch', hs', hinp⟩ := hb b (.inl rfl)
    rw [hs] at hs'
    cases hs'
    exact pick_eq_nil ū (fun m' hm => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
      rw [hinp e he]; decide)
  | .ex _ _ G, hp, ht, hb, hc => Goal.noCreate_of_v11 (G := G) hp ht hb hc
  | .neg _ _ _, hp, _, _, _ => hp.elim
  | .agg _ _ _ _ _ _, hp, _, _, _ => hp.elim

/-- **A predicate that is eligible in v0.11 is flat** (§3.6): its reachable predicates have no
relation position and create no value, so they may form one recursive group. -/
theorem Eligible.flat {P : Program} {cls : Sym → List (List Var × Goal)} {root : Sym}
    (he : Eligible P cls root)
    (hpl : ∀ q, PReach cls root q → ∀ c, c ∈ cls q → c.2.AllCalls (fun r => r.inst = Inst.id)) :
    FlatFor P.D cls (fun _ => 0) root where
  sig := fun q hq => by
    obtain ⟨sig, hs, h⟩ := he.outs q hq
    exact ⟨sig, hs, fun e hm => (h e hm).2⟩
  plain := hpl
  rank := fun _ _ _ _ _ _ => Nat.le_refl _
  groups := fun q hq => .inr fun q' sig hq' _ hs c hc => by
    have hrel : relParams sig c.1 = [] := by
      obtain ⟨sig', hs', h⟩ := he.outs q' hq'
      rw [hs] at hs'
      cases hs'
      exact pick_eq_nil c.1 (fun m' hm => by
        obtain ⟨e, hm', rfl⟩ := List.mem_map.1 hm
        rw [(h e hm').1]; decide)
    rw [hrel]
    refine Goal.noCreate_of_v11 (he.positive q' hq' c hc) (he.terms q' hq' c hc)
      (he.tests q' hq' c hc) (fun q'' hcall => ?_)
    obtain ⟨sig', hs', h⟩ := he.outs q'' (.step hq' hc hcall)
    exact ⟨sig', hs', fun e hm => (h e hm).1⟩

end StreamLog
