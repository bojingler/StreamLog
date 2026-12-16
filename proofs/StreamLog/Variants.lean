/-
StreamLog v0.10.1, §1.7 and §4.2: fresh variants exist.

S-CALL takes variants of the clauses apart from the branch (§1.7). That such
variants exist, for any finite set of variables to avoid, was the hypothesis
`VariantsExist` of Lemma 5(b). For the variants of §1.7 as a relation
(`clauseVariants`, `RenameTask.lean`) it is a lemma: one renaming moves every
variable of the clauses of `p` outside the set (`Ren.apart`, built from
transpositions), and the clauses renamed by it are variants
(`variantsExist_of_clauses`). Lemma 5(b) then holds without the hypothesis
(`lemma5_b_progress_clauses`).
-/
import StreamLog.RenameTask
import StreamLog.SearchProgress

namespace StreamLog

/-! ### Transpositions -/

/-- The transposition of `a` and `b`. -/
def Ren.swap (a b : Nat) : Ren where
  f x := if x = a then b else if x = b then a else x
  g x := if x = a then b else if x = b then a else x
  gf x := by
    by_cases ha : x = a
    · subst ha
      by_cases hb : b = x
      · subst hb; simp
      · simp [hb]
    · by_cases hb : x = b
      · subst hb; simp [ha]
      · simp [ha, hb]
  fg x := by
    by_cases ha : x = a
    · subst ha
      by_cases hb : b = x
      · subst hb; simp
      · simp [hb]
    · by_cases hb : x = b
      · subst hb; simp [ha]
      · simp [ha, hb]

theorem Ren.swap_left (a b : Nat) : (Ren.swap a b).f a = b := by
  simp [Ren.swap]

theorem Ren.swap_other {a b x : Nat} (ha : x ≠ a) (hb : x ≠ b) : (Ren.swap a b).f x = x := by
  simp [Ren.swap, ha, hb]

/-- **A renaming apart.** For every finite list `V` of variables and every
finite set `l` to avoid, some renaming sends every variable of `V` outside
`l`. -/
theorem Ren.apart : ∀ (V l : List Nat), ∃ ρ : Ren, ∀ v, v ∈ V → ρ.f v ∉ l
  | [], _ => ⟨Ren.id, fun _ h => by cases h⟩
  | v :: V, l => by
    obtain ⟨ρ, hρ⟩ := Ren.apart V l
    by_cases hv : ρ.f v ∈ l
    · obtain ⟨w, hw⟩ := exists_fresh (l ++ V.map ρ.f ++ [ρ.f v])
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
      obtain ⟨⟨hwl, hwV⟩, -⟩ := hw
      refine ⟨ρ.comp (Ren.swap (ρ.f v) w), fun u hu => ?_⟩
      show (Ren.swap (ρ.f v) w).f (ρ.f u) ∉ l
      by_cases huv : u = v
      · subst huv
        rw [Ren.swap_left]
        exact hwl
      · rcases List.mem_cons.mp hu with rfl | hu'
        · exact absurd rfl huv
        · have h₁ : ρ.f u ≠ ρ.f v := fun e => huv (ρ.f_inj e)
          have h₂ : ρ.f u ≠ w := fun e => hwV (e ▸ List.mem_map.mpr ⟨u, hu', rfl⟩)
          rw [Ren.swap_other h₁ h₂]
          exact hρ u hu'
    · refine ⟨ρ, fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact hv
      · exact hρ u hu'

/-! ### Fresh variants of the clauses -/

theorem Goal.vars_tsubst (σ : Inst) : ∀ G : Goal, (G.tsubst σ).vars = G.vars
  | .nil => rfl
  | .unify t₁ t₂ G => by
    simp only [Goal.tsubst, Goal.vars]
    rw [Goal.vars_tsubst σ G]
  | .call p ū G => by
    simp only [Goal.tsubst, Goal.vars]
    rw [Goal.vars_tsubst σ G]
  | .ex x τ G => by
    simp only [Goal.tsubst, Goal.vars]
    rw [Goal.vars_tsubst σ G]
  | .neg p ū G => by
    simp only [Goal.tsubst, Goal.vars]
    rw [Goal.vars_tsubst σ G]
  | .agg k d zs p ū G => by
    simp only [Goal.tsubst, Goal.vars, List.map_map]
    rw [Goal.vars_tsubst σ G]
    rfl

/-- The clauses `cs₀`, each renamed by `ρ`, at the instance `σ`, are a list
of variants of them. -/
theorem VariantList.of_ren (σ : Inst) (ρ : Ren) :
    ∀ cs₀ : List (List Var × Goal),
      VariantList σ (cs₀.map (fun c₀ => (c₀.1.map ρ.f, (c₀.2.ren ρ Ren.id).tsubst σ))) cs₀
  | [] => trivial
  | _ :: cs₀ => ⟨⟨ρ, rfl⟩, VariantList.of_ren σ ρ cs₀⟩

/-- **Fresh variants exist** for the variants of §1.7: a declared predicate
has variants of its clauses, at every instance of its signature, apart from
any finite set of variables. -/
theorem variantsExist_of_clauses {P : Program} {cls : Sym → List (List Var × Goal)}
    (h : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs) : VariantsExist P := by
  intro p sig hs l
  obtain ⟨sig₀, hsig, hi, _⟩ := hs
  let V : List Var := ((cls p.sym).map (fun c => c.1 ++ c.2.vars)).flatten
  obtain ⟨ρ, hρ⟩ := Ren.apart V l
  refine ⟨(cls p.sym).map (fun c₀ => (c₀.1.map ρ.f, (c₀.2.ren ρ Ren.id).tsubst p.inst)),
    (h p _).mpr ⟨⟨sig₀, hsig⟩, hi, VariantList.of_ren p.inst ρ (cls p.sym)⟩, ?_⟩
  intro c hc z hz
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  simp only at hz
  rw [Goal.vars_tsubst, Goal.vars_ren, ← List.map_append] at hz
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
  exact hρ v (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨c₀, hc₀, rfl⟩, hv⟩)

/-- **Lemma 5(b), an S-rule applies**, without hypotheses, for a program
whose S-CALL takes the variants of §1.7. -/
theorem lemma5_b_progress_clauses {P : Program} {cls : Sym → List (List Var × Goal)}
    (h : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs) (hA : P.AggTyped)
    {Δ : NCtx} {ū : List Term} {τs : List Ty} {b : Branch} (Ξ : Stack)
    (hb : WellModed P.D Δ ū τs b) (hna : b.2 ≠ .nil) : ∃ Ξ', SStep P (b :: Ξ) Ξ' :=
  lemma5_b_progress' (variantsExist_of_clauses h) hA Ξ hb hna

end StreamLog
