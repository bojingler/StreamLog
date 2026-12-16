/-
StreamLog v0.10.1, §4.2: Lemma 5(b), the half "an S-rule applies".

`lemma5_b` (in `Search.lean`) is the preservation half: whatever a step puts
in place of a well-moded branch is well-moded. This file adds that a
well-moded branch that is not an answer has a step, whatever the rest of the
stack is. In particular S-BUILTIN is never stuck: a selected built-in call
has a schema and values in its input positions (`WM.builtin_values`), and its
completions are given by a function (B2), so the rule needs nothing else.

Two existence facts enter as hypotheses of `lemma5_b_progress`, because the
rules of §3.4 presuppose them:

* `MguExists`: two unifiable terms have a most general unifier in the sense
  of the convention before Lemma 1. It is proved (`mguExists`, from
  `exists_mgu` in `Unify`), and `lemma5_b_progress'` is the statement with it
  discharged;
* `VariantsExist P`: a declared predicate has variants of its clauses, at
  every instance of its signature, apart from any finite set of variables
  (§1.7; `predVariants` is a parameter of `Program`, so this stays a
  hypothesis).

"Exactly one rule": which rule can apply is determined by the head of the
goal, by the shape of the rules of `SStep`; the only head with two rules is an
equation, and S-UNIFY and S-FAIL exclude each other (`IsMgu.unifiable`). A
call of a built-in is handled by S-BUILTIN alone: S-CALL is stated for
declared symbols (`.user p`) only.
-/
import StreamLog.Search

namespace StreamLog

/-- Unifiable terms have an mgu (in the sense of `IsMgu`). -/
def MguExists : Prop :=
  ∀ t₁ t₂ : Term, Unifiable [t₁] [t₂] → ∃ η : Subst, IsMgu η [t₁] [t₂]

/-- **Unifiable terms have an mgu**: the case of one equation of
`exists_mgu` (`Unify`). This discharges the hypothesis `MguExists`. -/
theorem mguExists : MguExists := fun _ _ hu => exists_mgu hu

/-- Every declared predicate has clause variants, at every instance of its
signature, apart from a given finite set of variables. -/
def VariantsExist (P : Program) : Prop :=
  ∀ p sig, HasPredSig P.D (.user p) sig → ∀ l : List Var,
    ∃ cs, P.predVariants p cs ∧ ∀ c, c ∈ cs → ∀ z, z ∈ c.1 ++ c.2.vars → z ∉ l

/-- S-UNIFY and S-FAIL exclude each other. -/
theorem IsMgu.unifiable {θ : Subst} {ts us : List Term} (h : IsMgu θ ts us) :
    Unifiable ts us :=
  ⟨θ, h.unif⟩

/-- **Lemma 5(b), an S-rule applies.** If `⟨r, G⟩` is well-moded and not an
answer, then some S-rule applies to `⟨r, G⟩ :: Ξ`, whatever `Ξ` is. -/
theorem lemma5_b_progress {P : Program} {Δ : NCtx} {ū : List Term} {τs : List Ty}
    (hex : MguExists) (hvar : VariantsExist P) (hA : P.AggTyped) {b : Branch} (Ξ : Stack)
    (hb : WellModed P.D Δ ū τs b) (hna : b.2 ≠ .nil) : ∃ Ξ', SStep P (b :: Ξ) Ξ' := by
  obtain ⟨r, G⟩ := b
  cases G with
  | nil => exact absurd rfl hna
  | unify t₁ t₂ G =>
    by_cases hu : Unifiable [t₁] [t₂]
    · obtain ⟨η, hη⟩ := hex t₁ t₂ hu
      exact ⟨_, SStep.unify hη⟩
    · exact ⟨_, SStep.fail hu⟩
  | ex x τ G =>
    obtain ⟨x', hfr⟩ := exists_fresh (x :: (Term.varsL r ++ G.vars))
    exact ⟨_, SStep.ex (fun e => hfr (List.mem_cons_of_mem _ (List.mem_append_left _ e)))
      (fun e => hfr (by rw [e]; exact List.mem_cons_self))
      (fun e => hfr (List.mem_cons_of_mem _ (List.mem_append_right _ e)))⟩
  | call p ū' G =>
    cases p with
    | builtin p =>
      have hwm : WM P.D Δ r τs (.call (.builtin p) ū' G) := hb.1
      obtain ⟨sch, hsch, hvals⟩ := WM.builtin_values hwm
      exact ⟨_, SStep.builtin hsch hvals⟩
    | user p =>
      have hwm : WM P.D Δ r τs (.call (.user p) ū' G) := hb.1
      obtain ⟨O, Γ, _, hG, _, _⟩ := hwm
      cases hG with
      | call hq _ =>
        obtain ⟨sig, hs, _, _⟩ := hq
        obtain ⟨cs, hcs, hfr⟩ := hvar p sig hs (Term.varsL r ++ Term.varsL ū' ++ G.vars)
        exact ⟨_, SStep.call hcs hfr⟩
  -- (p-not) makes every argument ground; in an all-`ᵘ` context that is a value.
  | neg p ū' G =>
    have hwm : WM P.D Δ r τs (.neg p ū' G) := hb.1
    obtain ⟨O, Γ, hU, hG, _, _⟩ := hwm
    cases hG with
    | neg _ hgr _ =>
      have hv : Term.varsL ū' = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro x hx
        obtain ⟨u, hu, hxu⟩ := Term.mem_varsL.mp hx
        rw [hU.gr_closed (hgr u hu)] at hxu
        cases hxu
      cases h : P.negates p ū' with
      | answer => exact ⟨_, SStep.notYes hv h⟩
      | exhausted => exact ⟨_, SStep.notNo hv h⟩
      | infinite => exact ⟨_, SStep.notDiv hv h⟩
  -- (p-agg) makes every variable of the atom outside the tuple ground, so none is left.
  | agg k d zs p ū' G =>
    have hwm : WM P.D Δ r τs (.agg k d zs p ū' G) := hb.1
    obtain ⟨O, Γ, hU, hG, _, _⟩ := hwm
    cases hG with
    | agg hfr hnd hq hgr htg hres _ _ =>
      have hz : ∀ x, x ∈ Term.varsL ū' → x ∈ zs.map Prod.fst := by
        intro x hx
        apply Classical.byContradiction
        intro hn
        have hgx := hgr x hx hn
        have hc := hU.gr_closed (t := .var x) (fun y hy => by
          simp only [Term.vars, List.mem_singleton] at hy; rw [hy]; exact hgx)
        simp [Term.vars] at hc
      cases h : P.collects p (canonAtom (zs.map Prod.fst) ū') zs.length with
      | exhausted S =>
        cases ha : P.aggregate k S with
        | none => exact ⟨_, SStep.aggNone hz h ha⟩
        | some v => exact ⟨_, SStep.aggVal hz h ha (hA hq hnd hfr htg hz hres h ha).1⟩
      | infinite => exact ⟨_, SStep.aggDiv hz h⟩

/-- **Lemma 5(b), an S-rule applies**, without the hypothesis `MguExists`
(proved: `mguExists`). The hypothesis `VariantsExist P` remains. -/
theorem lemma5_b_progress' {P : Program} {Δ : NCtx} {ū : List Term} {τs : List Ty}
    (hvar : VariantsExist P) (hA : P.AggTyped) {b : Branch} (Ξ : Stack)
    (hb : WellModed P.D Δ ū τs b) (hna : b.2 ≠ .nil) : ∃ Ξ', SStep P (b :: Ξ) Ξ' :=
  lemma5_b_progress mguExists hvar hA Ξ hb hna

end StreamLog
