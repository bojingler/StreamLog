/-
StreamLog v0.10.1, §3.4 and §4.2: Lemma 6(a), search determinism up to variant
equivalence.

Two branches are variants, `b ≐ b'`, if one is the other renamed by a
bijection of the variables; two stacks are variants if they have the same
length and are variants branch by branch, each pair by its own renaming
(§3.4, *Variant equivalence*). Lemma 6(a): if `Ξ₁ ≐ Ξ₂`, `Ξ₁ ⇝ Ξ₁'` and
`Ξ₂ ⇝ Ξ₂'`, then `Ξ₁' ≐ Ξ₂'`, and the head of `Ξ₁` is an answer iff the head
of `Ξ₂` is (`lemma6_a`). In particular all successors of one stack are
variants, whatever mgu representatives and fresh names are chosen
(`SStep.det`).

Hypotheses, as in the specification: the program's S-CALL takes the variants
of §1.7 (`clauseVariants`); the built-ins satisfy (B1)–(B4) and their
interpretations consist of values (`InterpGround`); the head branch of the
second stack is well-moded, which here enters only as "the binders of a goal
that begins with an equation are apart from the equation's variables"
(`Branch.UnifyApart`, which every well-moded branch has: `WellModed.unifyApart`).
-/
import StreamLog.MguVariant

namespace StreamLog

/-! ### Variant equivalence (§3.4) -/

/-- Two branches are variants: the second is the first renamed by a bijection of the
variables. -/
def Branch.Variant (b b' : Branch) : Prop := ∃ π : Ren, b' = b.ren π

/-- Two stacks are variants: the same length, and branch-wise variants, each pair by its
own renaming. -/
def Stack.Variant : Stack → Stack → Prop
  | [], [] => True
  | b :: Ξ, b' :: Ξ' => Branch.Variant b b' ∧ Stack.Variant Ξ Ξ'
  | _, _ => False

mutual
theorem Term.ren_id : ∀ t : Term, t.ren Ren.id Ren.id = t
  | .var _ => rfl
  | .const _ => rfl
  | .con _ args => by simp only [Term.ren]; rw [Term.renL_id args]
  | .name _ => rfl
  | .setv vs => by simp only [Term.ren]; rw [Term.renL_id vs]
theorem Term.renL_id : ∀ ts : List Term, Term.renL Ren.id Ren.id ts = ts
  | [] => rfl
  | t :: ts => by simp only [Term.renL]; rw [Term.ren_id t, Term.renL_id ts]
end

/-- The tuple of an aggregate, its variables renamed by `π`, is unchanged where `π` fixes them. -/
theorem Ren.tuple_fixed (π : Ren) {zs : List (Var × Ty)}
    (h : ∀ x, x ∈ zs.map Prod.fst → π.f x = x) : (zs.map fun z => (π.f z.1, z.2)) = zs :=
  (List.map_congr_left (fun z hz => by rw [h z.1 (List.mem_map.mpr ⟨z, hz, rfl⟩)])).trans (by simp)

theorem Goal.ren_id : ∀ G : Goal, G.ren Ren.id Ren.id = G
  | .nil => rfl
  | .unify t₁ t₂ G => by simp only [Goal.ren]; rw [Term.ren_id, Term.ren_id, Goal.ren_id G]
  | .call p ū G => by
    simp only [Goal.ren]
    rw [Goal.ren_id G, ← Term.renL_eq_map, Term.renL_id]
  | .ex x τ G => by simp only [Goal.ren]; rw [Goal.ren_id G]; rfl
  | .neg p ū G => by
    simp only [Goal.ren]
    rw [Goal.ren_id G, ← Term.renL_eq_map, Term.renL_id]
  | .agg k d zs p ū G => by
    simp only [Goal.ren]
    rw [Goal.ren_id G, ← Term.renL_eq_map, Term.renL_id, Term.ren_id,
      Ren.tuple_fixed Ren.id (fun _ _ => rfl)]

theorem Branch.ren_ren (π ρ : Ren) (b : Branch) : (b.ren π).ren ρ = b.ren (π.comp ρ) := by
  obtain ⟨r, G⟩ := b
  simp only [Branch.ren, List.map_map]
  rw [Goal.ren_ren, Ren.id_comp_id]
  congr 1
  exact List.map_congr_left (fun t _ => by
    simp only [Function.comp_apply]
    rw [Term.ren_ren, Ren.id_comp_id])

theorem Branch.Variant.refl (b : Branch) : Branch.Variant b b := by
  refine ⟨Ren.id, ?_⟩
  obtain ⟨r, G⟩ := b
  simp only [Branch.ren]
  rw [Goal.ren_id, ← Term.renL_eq_map, Term.renL_id]

theorem Branch.Variant.trans {b b' b'' : Branch} (h : Branch.Variant b b')
    (h' : Branch.Variant b' b'') : Branch.Variant b b'' := by
  obtain ⟨π, rfl⟩ := h
  obtain ⟨ρ, rfl⟩ := h'
  exact ⟨π.comp ρ, Branch.ren_ren π ρ b⟩

theorem Stack.Variant.refl : ∀ Ξ : Stack, Stack.Variant Ξ Ξ
  | [] => trivial
  | b :: Ξ => ⟨Branch.Variant.refl b, Stack.Variant.refl Ξ⟩

theorem Stack.Variant.trans : ∀ {Ξ Ξ' Ξ'' : Stack}, Stack.Variant Ξ Ξ' →
    Stack.Variant Ξ' Ξ'' → Stack.Variant Ξ Ξ''
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, ⟨h₁, h₂⟩, ⟨h₁', h₂'⟩ => ⟨h₁.trans h₁', Stack.Variant.trans h₂ h₂'⟩
  | [], _ :: _, _, h, _ => h.elim
  | _ :: _, [], _, h, _ => h.elim
  | [], [], _ :: _, _, h => h.elim
  | _ :: _, _ :: _, [], _, h => h.elim

theorem Stack.Variant.append : ∀ {A A' R R' : Stack}, Stack.Variant A A' →
    Stack.Variant R R' → Stack.Variant (A ++ R) (A' ++ R')
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, _, _, ⟨h₁, h₂⟩, h => ⟨h₁, Stack.Variant.append h₂ h⟩
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim

theorem Stack.Variant.map (π : Ren) : ∀ Ξ : Stack, Stack.Variant Ξ (Ξ.map (Branch.ren π))
  | [] => trivial
  | _ :: Ξ => ⟨⟨π, rfl⟩, Stack.Variant.map π Ξ⟩

/-! ### Renamings that leave the variables of a term or goal alone -/

mutual
theorem Term.ren_fixed (π : Ren) :
    ∀ t : Term, (∀ y, y ∈ t.vars → π.f y = y) → t.ren π Ren.id = t
  | .var x, h => by
    show Term.var (π.f x) = .var x
    rw [h x (List.mem_cons.mpr (Or.inl rfl))]
  | .const _, _ => rfl
  | .con _ args, h => by simp only [Term.ren]; rw [Term.renL_fixed π args h]
  | .name _, _ => rfl
  | .setv vs, h => by simp only [Term.ren]; rw [Term.renL_fixed π vs h]
theorem Term.renL_fixed (π : Ren) :
    ∀ ts : List Term, (∀ y, y ∈ Term.varsL ts → π.f y = y) → Term.renL π Ren.id ts = ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Term.renL]
    rw [Term.ren_fixed π t (fun y hy => h y (List.mem_append.mpr (Or.inl hy))),
      Term.renL_fixed π ts (fun y hy => h y (List.mem_append.mpr (Or.inr hy)))]
end

theorem Term.map_ren_fixed (π : Ren) {ts : List Term} (h : ∀ y, y ∈ Term.varsL ts → π.f y = y) :
    ts.map (Term.ren π Ren.id) = ts := by
  rw [← Term.renL_eq_map]; exact Term.renL_fixed π ts h

theorem Goal.ren_fixed (π : Ren) :
    ∀ G : Goal, (∀ y, y ∈ G.vars → π.f y = y) → G.ren π Ren.id = G
  | .nil, _ => rfl
  | .unify t₁ t₂ G, h => by
    simp only [Goal.ren]
    rw [Term.ren_fixed π t₁ (fun y hy => h y (by simp [Goal.vars, hy])),
      Term.ren_fixed π t₂ (fun y hy => h y (by simp [Goal.vars, hy])),
      Goal.ren_fixed π G (fun y hy => h y (by simp [Goal.vars, hy]))]
  | .call p ū G, h => by
    simp only [Goal.ren]
    rw [Term.map_ren_fixed π (fun y hy => h y (by simp [Goal.vars, hy])),
      Goal.ren_fixed π G (fun y hy => h y (by simp [Goal.vars, hy]))]
  | .ex x τ G, h => by
    simp only [Goal.ren]
    rw [h x (by simp [Goal.vars]), Goal.ren_fixed π G (fun y hy => h y (by simp [Goal.vars, hy]))]
  | .neg p ū G, h => by
    simp only [Goal.ren]
    rw [Term.map_ren_fixed π (fun y hy => h y (by simp [Goal.vars, hy])),
      Goal.ren_fixed π G (fun y hy => h y (by simp [Goal.vars, hy]))]
  | .agg k d zs p ū G, h => by
    simp only [Goal.ren]
    rw [Term.ren_fixed π d (fun y hy => h y (by simp [Goal.vars, hy])),
      Ren.tuple_fixed π (fun y hy => h y (by
        simp only [Goal.vars, List.mem_append]; exact Or.inl (Or.inl (Or.inr hy)))),
      Term.map_ren_fixed π (fun y hy => h y (by simp [Goal.vars, hy])),
      Goal.ren_fixed π G (fun y hy => h y (by simp [Goal.vars, hy]))]

mutual
theorem Term.ren_congr (ρ ρ' ν : Ren) :
    ∀ t : Term, (∀ y, y ∈ t.vars → ρ.f y = ρ'.f y) → t.ren ρ ν = t.ren ρ' ν
  | .var x, h => by
    show Term.var (ρ.f x) = .var (ρ'.f x)
    rw [h x (List.mem_cons.mpr (Or.inl rfl))]
  | .const _, _ => rfl
  | .con _ args, h => by simp only [Term.ren]; rw [Term.renL_congr ρ ρ' ν args h]
  | .name _, _ => rfl
  | .setv vs, h => by simp only [Term.ren]; rw [Term.renL_congr ρ ρ' ν vs h]
theorem Term.renL_congr (ρ ρ' ν : Ren) :
    ∀ ts : List Term, (∀ y, y ∈ Term.varsL ts → ρ.f y = ρ'.f y) → Term.renL ρ ν ts = Term.renL ρ' ν ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Term.renL]
    rw [Term.ren_congr ρ ρ' ν t (fun y hy => h y (List.mem_append.mpr (Or.inl hy))),
      Term.renL_congr ρ ρ' ν ts (fun y hy => h y (List.mem_append.mpr (Or.inr hy)))]
end

theorem Goal.ren_congr (ρ ρ' ν : Ren) :
    ∀ G : Goal, (∀ y, y ∈ G.vars → ρ.f y = ρ'.f y) → G.ren ρ ν = G.ren ρ' ν
  | .nil, _ => rfl
  | .unify t₁ t₂ G, h => by
    simp only [Goal.ren]
    rw [Term.ren_congr ρ ρ' ν t₁ (fun y hy => h y (by simp [Goal.vars, hy])),
      Term.ren_congr ρ ρ' ν t₂ (fun y hy => h y (by simp [Goal.vars, hy])),
      Goal.ren_congr ρ ρ' ν G (fun y hy => h y (by simp [Goal.vars, hy]))]
  | .call p ū G, h => by
    simp only [Goal.ren]
    rw [Goal.ren_congr ρ ρ' ν G (fun y hy => h y (by simp [Goal.vars, hy])), ← Term.renL_eq_map,
      ← Term.renL_eq_map, Term.renL_congr ρ ρ' ν ū (fun y hy => h y (by simp [Goal.vars, hy]))]
  | .ex x τ G, h => by
    simp only [Goal.ren]
    rw [h x (by simp [Goal.vars]), Goal.ren_congr ρ ρ' ν G (fun y hy => h y (by simp [Goal.vars, hy]))]
  | .neg p ū G, h => by
    simp only [Goal.ren]
    rw [Goal.ren_congr ρ ρ' ν G (fun y hy => h y (by simp [Goal.vars, hy])), ← Term.renL_eq_map,
      ← Term.renL_eq_map, Term.renL_congr ρ ρ' ν ū (fun y hy => h y (by simp [Goal.vars, hy]))]
  | .agg k d zs p ū G, h => by
    simp only [Goal.ren]
    rw [Goal.ren_congr ρ ρ' ν G (fun y hy => h y (by simp [Goal.vars, hy])), ← Term.renL_eq_map,
      ← Term.renL_eq_map, Term.renL_congr ρ ρ' ν ū (fun y hy => h y (by simp [Goal.vars, hy])),
      Term.ren_congr ρ ρ' ν d (fun y hy => h y (by simp [Goal.vars, hy]))]
    congr 1
    exact List.map_congr_left (fun z hz => by
      rw [h z.1 (by
        simp only [Goal.vars, List.mem_append]
        exact Or.inl (Or.inl (Or.inr (List.mem_map.mpr ⟨z, hz, rfl⟩))))])

/-! ### One step replaces the head -/

/-- A step of a stack replaces its head by the branches of a step of the head alone. -/
theorem SStep.head {P : Program} {b : Branch} {R Ξ' : Stack} (h : SStep P (b :: R) Ξ') :
    ∃ N, Ξ' = N ++ R ∧ SStep P [b] N := by
  cases h with
  | unify hη => exact ⟨[_], rfl, .unify hη⟩
  | fail hn => exact ⟨[], rfl, .fail hn⟩
  | ex h₁ h₂ h₃ => exact ⟨[_], rfl, .ex h₁ h₂ h₃⟩
  | @call r p ū G _ cs hcs hfr =>
    refine ⟨_, rfl, ?_⟩
    have := SStep.call (r := r) (G := G) (Ξ := []) hcs hfr
    rwa [List.append_nil] at this
  | @builtin r b ū G _ sch hb hin =>
    refine ⟨_, rfl, ?_⟩
    have := SStep.builtin (r := r) (G := G) (Ξ := []) hb hin
    rwa [List.append_nil] at this
  | notYes h₁ h₂ => exact ⟨[], rfl, .notYes h₁ h₂⟩
  | notNo h₁ h₂ => exact ⟨[_], rfl, .notNo h₁ h₂⟩
  | notDiv h₁ h₂ => exact ⟨[_], rfl, .notDiv h₁ h₂⟩
  | aggVal h₁ h₂ h₃ h₄ => exact ⟨[_], rfl, .aggVal h₁ h₂ h₃ h₄⟩
  | aggNone h₁ h₂ h₃ => exact ⟨[], rfl, .aggNone h₁ h₂ h₃⟩
  | aggDiv h₁ h₂ => exact ⟨[_], rfl, .aggDiv h₁ h₂⟩

/-! ### From one branch, all successors are variants -/

/-- The binders of a goal that begins with an equation are apart from the variables of the
equation. Every well-moded branch has it (`WellModed.unifyApart`). -/
def Branch.UnifyApart (b : Branch) : Prop :=
  ∀ t₁ t₂ G, b.2 = .unify t₁ t₂ G → ∀ x, x ∈ G.bv → x ∉ Term.varsL [t₁] ++ Term.varsL [t₂]

theorem WellModed.unifyApart {D : Decls} {Δ : NCtx} {ū : List Term} {τs : List Ty} {b : Branch}
    (h : WellModed D Δ ū τs b) : b.UnifyApart := by
  intro t₁ t₂ G hG x hx hmem
  obtain ⟨⟨O, Γ, _, hty, _⟩, _⟩ := h
  rw [hG] at hty
  cases hty with
  | unify h₁ h₂ hrest =>
    have hfresh := hrest.bv_fresh x hx
    have hdom : Γ x ≠ none := by
      simp only [Term.varsL, List.append_nil, List.mem_append] at hmem
      rcases hmem with hm | hm
      · exact h₁.vars_dom x hm
      · exact h₂.vars_dom x hm
    apply hdom
    unfold Ctx.markEq at hfresh
    split at hfresh
    · exact Ctx.mark_eq_none.mp hfresh
    · exact hfresh

section Det

variable {P : Program} {cls : Sym → List (List Var × Goal)}

/-- The successors that S-CALL gives for two lists of variants of the same clauses, in
order, each apart from the branch, are variants branch by branch. -/
theorem call_variants (r ū : List Term) (G : Goal) (σ : Inst) :
    ∀ {cs cs' cs₀ : List (List Var × Goal)}, VariantList σ cs cs₀ → VariantList σ cs' cs₀ →
      (∀ c, c ∈ cs → ∀ z, z ∈ c.1 ++ c.2.vars → z ∉ Term.varsL r ++ Term.varsL ū ++ G.vars) →
      (∀ c, c ∈ cs' → ∀ z, z ∈ c.1 ++ c.2.vars → z ∉ Term.varsL r ++ Term.varsL ū ++ G.vars) →
      Stack.Variant (cs.map (fun c => (r, (c.2 ▹ₚ G).subst (Subst.zip c.1 ū))))
        (cs'.map (fun c => (r, (c.2 ▹ₚ G).subst (Subst.zip c.1 ū))))
  | [], [], [], _, _, _, _ => trivial
  | c :: cs, c' :: cs', c₀ :: cs₀, ⟨⟨ρ, hc⟩, hl⟩, ⟨⟨ρ', hc'⟩, hl'⟩, hf, hf' => by
    subst hc hc'
    refine ⟨?_, call_variants r ū G σ hl hl'
      (fun c hc => hf c (List.mem_cons.mpr (Or.inr hc)))
      (fun c hc => hf' c (List.mem_cons.mpr (Or.inr hc)))⟩
    -- The variables of the clause, and those of the branch.
    let V₀ := c₀.1 ++ c₀.2.vars
    let B := Term.varsL r ++ Term.varsL ū ++ G.vars
    have vars_of : ∀ ρ'' : Ren, (c₀.1.map ρ''.f ++ ((c₀.2.ren ρ'' Ren.id).tsubst σ).vars) =
        V₀.map ρ''.f := by
      intro ρ''
      rw [Goal.vars_tsubst, Goal.vars_ren, List.map_append]
    have apart : ∀ v, v ∈ V₀ → ρ.f v ∉ B := by
      intro v hv
      have := hf _ (List.mem_cons.mpr (Or.inl rfl)) (ρ.f v)
      rw [vars_of ρ] at this
      exact this (List.mem_map.mpr ⟨v, hv, rfl⟩)
    have apart' : ∀ v, v ∈ V₀ → ρ'.f v ∉ B := by
      intro v hv
      have := hf' _ (List.mem_cons.mpr (Or.inl rfl)) (ρ'.f v)
      rw [vars_of ρ'] at this
      exact this (List.mem_map.mpr ⟨v, hv, rfl⟩)
    -- The renaming: `ρ v ↦ ρ' v` on the clause, the identity on the branch.
    let f : Nat → Nat := fun y => if ρ.g y ∈ V₀ then ρ'.f (ρ.g y) else y
    let A := V₀.map ρ.f ++ B
    have fimg : ∀ v, v ∈ V₀ → f (ρ.f v) = ρ'.f v := by
      intro v hv
      simp only [f, ρ.gf, hv, ite_true]
    have fB : ∀ y, y ∈ B → f y = y := by
      intro y hy
      have : ρ.g y ∉ V₀ := fun hv => apart _ hv (by rw [ρ.fg]; exact hy)
      simp only [f, this, ite_false]
    have hinj : ∀ a, a ∈ A → ∀ b, b ∈ A → f a = f b → a = b := by
      intro a ha b hb e
      have side : ∀ y, y ∈ A → (∃ v, v ∈ V₀ ∧ y = ρ.f v) ∨ y ∈ B := by
        intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
          exact Or.inl ⟨v, hv, rfl⟩
        · exact Or.inr hy
      rcases side a ha with ⟨v, hv, rfl⟩ | haB <;> rcases side b hb with ⟨w, hw, rfl⟩ | hbB
      · rw [fimg v hv, fimg w hw] at e
        rw [ρ'.f_inj e]
      · rw [fimg v hv, fB b hbB] at e
        exact absurd (e ▸ hbB) (apart' v hv)
      · rw [fB a haB, fimg w hw] at e
        exact absurd (e ▸ haB) (apart' w hw)
      · rwa [fB a haB, fB b hbB] at e
    obtain ⟨π, hπ, _⟩ := Ren.extend f (A ++ A.map f) A hinj
      (fun a ha => ⟨List.mem_append.mpr (Or.inl ha),
        List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨a, ha, rfl⟩))⟩)
    have πB : ∀ y, y ∈ B → π.f y = y := fun y hy =>
      (hπ y (List.mem_append.mpr (Or.inr hy))).trans (fB y hy)
    have πV : ∀ v, v ∈ V₀ → π.f (ρ.f v) = ρ'.f v := fun v hv =>
      (hπ _ (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨v, hv, rfl⟩)))).trans (fimg v hv)
    refine ⟨π, ?_⟩
    simp only [Branch.ren]
    have hr : r.map (Term.ren π Ren.id) = r :=
      Term.map_ren_fixed π (fun y hy => πB y (by simp [B, hy]))
    have hū : ū.map (Term.ren π Ren.id) = ū :=
      Term.map_ren_fixed π (fun y hy => πB y (by simp [B, hy]))
    have hG : G.ren π Ren.id = G := Goal.ren_fixed π G (fun y hy => πB y (by simp [B, hy]))
    have hbody : ((c₀.2.ren ρ Ren.id).tsubst σ).ren π Ren.id = (c₀.2.ren ρ' Ren.id).tsubst σ := by
      rw [Goal.tsubst_ren, Goal.ren_ren, Ren.id_comp_id]
      congr 1
      exact Goal.ren_congr _ _ _ c₀.2 (fun v hv =>
        πV v (List.mem_append.mpr (Or.inr hv)))
    have hparams : (c₀.1.map ρ.f).map π.f = c₀.1.map ρ'.f := by
      rw [List.map_map]
      exact List.map_congr_left (fun v hv => πV v (List.mem_append.mpr (Or.inl hv)))
    rw [hr, Goal.subst_ren, Goal.thread_ren, Subst.zip_ren, hbody, hG, hparams, hū]
  | [], _ :: _, [], _, h, _, _ => h.elim
  | [], _ :: _, _ :: _, h, _, _, _ => h.elim
  | _ :: _, [], [], h, _, _, _ => h.elim
  | _ :: _, [], _ :: _, _, h, _, _ => h.elim
  | [], [], _ :: _, h, _, _, _ => h.elim
  | _ :: _, _ :: _, [], h, _, _, _ => h.elim

/-- **From one branch, all successors are variants** (Lemma 6(a), the part about one
stack): whatever mgu representative and fresh variables two steps choose. -/
theorem SStep.det (hcv : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs)
    {b : Branch} (hb : b.UnifyApart) {N N' : Stack} (h : SStep P [b] N) (h' : SStep P [b] N') :
    Stack.Variant N N' := by
  cases h with
  | @unify r t₁ t₂ G _ η hη =>
    cases h' with
    | @unify _ _ _ _ _ η' hη' =>
      obtain ⟨π, hπ⟩ := hη.goal_variant hη'
      obtain ⟨e₁, e₂⟩ := hπ r G (hb t₁ t₂ G rfl)
      refine ⟨⟨π, ?_⟩, trivial⟩
      simp only [Branch.ren]
      rw [e₁, e₂]
    | fail hn => exact absurd hη.unifiable hn
  | fail hn =>
    cases h' with
    | unify hη => exact absurd hη.unifiable hn
    | fail _ => trivial
  | @ex r x τ G _ x' h₁ h₂ h₃ =>
    cases h' with
    | @ex _ _ _ _ _ x'' h₁' h₂' h₃' =>
      refine ⟨⟨Ren.swap x' x'', ?_⟩, trivial⟩
      have fix : ∀ y, y ≠ x' → y ≠ x'' → (Ren.swap x' x'').f y = y :=
        fun y a b => Ren.swap_other a b
      simp only [Branch.ren]
      have hr : r.map (Term.ren (Ren.swap x' x'') Ren.id) = r :=
        Term.map_ren_fixed _ (fun y hy => fix y (fun e => h₁ (e ▸ hy)) (fun e => h₁' (e ▸ hy)))
      have hG : G.ren (Ren.swap x' x'') Ren.id = G :=
        Goal.ren_fixed _ G (fun y hy => fix y (fun e => h₃ (e ▸ hy)) (fun e => h₃' (e ▸ hy)))
      rw [hr, Goal.subst_ren, hG, Subst.ren_single, fix x (Ne.symm h₂) (Ne.symm h₂')]
      simp [Term.ren, Ren.swap_left]
  | @call r p ū G _ cs hcs hfr =>
    cases h' with
    | @call _ _ _ _ _ cs' hcs' hfr' =>
      obtain ⟨_, _, hl⟩ := (hcv p cs).mp hcs
      obtain ⟨_, _, hl'⟩ := (hcv p cs').mp hcs'
      rw [List.append_nil, List.append_nil]
      exact call_variants r ū G p.inst hl hl' hfr hfr'
  | @builtin r b ū G _ sch hb' hin =>
    cases h' with
    | @builtin _ _ _ _ _ sch' hb'' _ =>
      rw [hb'] at hb''
      cases hb''
      exact Stack.Variant.refl _
  -- S-NOT and S-AGG read one outcome, so two steps of one branch take the same case.
  | notYes _ h₂ =>
    cases h' with
    | notYes _ _ => trivial
    | notNo _ h₂' => rw [h₂] at h₂'; cases h₂'
    | notDiv _ h₂' => rw [h₂] at h₂'; cases h₂'
  | notNo _ h₂ =>
    cases h' with
    | notYes _ h₂' => rw [h₂] at h₂'; cases h₂'
    | notNo _ _ => exact Stack.Variant.refl _
    | notDiv _ h₂' => rw [h₂] at h₂'; cases h₂'
  | notDiv _ h₂ =>
    cases h' with
    | notYes _ h₂' => rw [h₂] at h₂'; cases h₂'
    | notNo _ h₂' => rw [h₂] at h₂'; cases h₂'
    | notDiv _ _ => exact Stack.Variant.refl _
  | aggVal _ h₂ h₃ _ =>
    cases h' with
    | aggVal _ h₂' h₃' _ =>
      rw [h₂] at h₂'; cases h₂'
      rw [h₃] at h₃'; cases h₃'
      exact Stack.Variant.refl _
    | aggNone _ h₂' h₃' =>
      rw [h₂] at h₂'; cases h₂'
      rw [h₃] at h₃'; cases h₃'
    | aggDiv _ h₂' => rw [h₂] at h₂'; cases h₂'
  | aggNone _ h₂ h₃ =>
    cases h' with
    | aggVal _ h₂' h₃' _ =>
      rw [h₂] at h₂'; cases h₂'
      rw [h₃] at h₃'; cases h₃'
    | aggNone _ _ _ => trivial
    | aggDiv _ h₂' => rw [h₂] at h₂'; cases h₂'
  | aggDiv _ h₂ =>
    cases h' with
    | aggVal _ h₂' _ _ => rw [h₂] at h₂'; cases h₂'
    | aggNone _ h₂' _ => rw [h₂] at h₂'; cases h₂'
    | aggDiv _ _ => exact Stack.Variant.refl _

/-- **Lemma 6(a)** (search determinism, steps). If `Ξ₁ ≐ Ξ₂`, `Ξ₁ ⇝ Ξ₁'` and
`Ξ₂ ⇝ Ξ₂'`, then `Ξ₁' ≐ Ξ₂'`; and the head of `Ξ₁` is an answer iff the head of `Ξ₂` is.
For a program whose S-CALL takes the variants of §1.7, whose built-ins satisfy (B1)–(B4)
with interpretations of values, and a head branch of `Ξ₂` whose goal's binders are apart
from an equation at its head (true of every well-moded branch). -/
theorem lemma6_a (hcv : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs)
    (hB : BuiltinsOk P) (hI : P.InterpGround) {Ξ₁ Ξ₂ Ξ₁' Ξ₂' : Stack}
    (hv : Stack.Variant Ξ₁ Ξ₂) (hb : ∀ b, Ξ₂.head? = some b → b.UnifyApart)
    (h₁ : SStep P Ξ₁ Ξ₁') (h₂ : SStep P Ξ₂ Ξ₂') :
    Stack.Variant Ξ₁' Ξ₂' ∧
      ((∃ r, Ξ₁.head? = some (r, .nil)) ↔ (∃ r, Ξ₂.head? = some (r, .nil))) := by
  cases Ξ₁ with
  | nil => cases h₁
  | cons b₁ R₁ =>
    cases Ξ₂ with
    | nil => exact hv.elim
    | cons b₂ R₂ =>
      obtain ⟨⟨π₀, rfl⟩, hR⟩ := hv
      obtain ⟨N₁, rfl, hN₁⟩ := h₁.head
      obtain ⟨N₂, rfl, hN₂⟩ := h₂.head
      have hV := clauseVariants_ren hcv
      have hren : SStep P [b₁.ren π₀] (N₁.map (Branch.ren π₀)) := hN₁.ren π₀ hV hB hI
      have hdet := SStep.det hcv (hb _ rfl) hren hN₂
      refine ⟨Stack.Variant.append ((Stack.Variant.map π₀ N₁).trans hdet) hR, ?_⟩
      obtain ⟨r, G⟩ := b₁
      constructor
      · rintro ⟨r', e⟩
        simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨_, rfl⟩ := e
        exact ⟨_, rfl⟩
      · rintro ⟨r', e⟩
        simp only [Branch.ren, List.head?_cons, Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨_, hG⟩ := e
        cases G <;> simp [Goal.ren] at hG
        exact ⟨_, rfl⟩

/-! ### Lemma 6(b): the answers agree step for step -/

/-- `R` in exactly `n` steps from `a`. -/
inductive StarN {α : Type} (R : α → α → Prop) (a : α) : Nat → α → Prop where
  | refl : StarN R a 0 a
  | tail {n : Nat} {b c : α} : StarN R a n b → R b c → StarN R a (n + 1) c

theorem StarN.star {α : Type} {R : α → α → Prop} {a : α} {n : Nat} {b : α}
    (h : StarN R a n b) : Star R a b := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact .tail ih hs

/-- One step of the reference traversal from two configurations whose stacks are
variants and whose answers agree, both of well-moded branches, keeps them so. -/
theorem DStep.det (hP : P.Ok) (hcv : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs)
    (hI : P.InterpGround) {Δ : NCtx} {ū : List Term} {τs : List Ty}
    {Ξ₁ Ξ₂ : Stack} {Y₁ Y₂ : List Subst} {c₁' c₂' : IterCfg}
    (hv : Stack.Variant Ξ₁ Ξ₂) (hY : Y₁ = Y₂)
    (hw₁ : ∀ b, b ∈ Ξ₁ → WellModed P.D Δ ū τs b) (hw₂ : ∀ b, b ∈ Ξ₂ → WellModed P.D Δ ū τs b)
    (h₁ : DStep P ū (Ξ₁, Y₁) c₁') (h₂ : DStep P ū (Ξ₂, Y₂) c₂') :
    Stack.Variant c₁'.1 c₂'.1 ∧ c₁'.2 = c₂'.2 := by
  have hu : ∀ b, Ξ₂.head? = some b → b.UnifyApart := by
    intro b hb
    apply WellModed.unifyApart (D := P.D) (Δ := Δ) (ū := ū) (τs := τs)
    apply hw₂
    cases Ξ₂ with
    | nil => cases hb
    | cons b' Ξ' =>
      simp only [List.head?_cons, Option.some.injEq] at hb
      rw [hb]
      exact List.mem_cons.mpr (Or.inl rfl)
  cases h₁ with
  | step s₁ =>
    cases h₂ with
    | step s₂ => exact ⟨(lemma6_a hcv hP.builtins hI hv hu s₁ s₂).1, hY⟩
    | yield _ =>
      -- The head of the second stack is an answer, so is that of the first: no S-rule.
      cases Ξ₁ with
      | nil => cases s₁
      | cons b₁ R₁ =>
        obtain ⟨⟨π, e⟩, _⟩ := hv
        obtain ⟨r₁, G₁⟩ := b₁
        simp only [Branch.ren, Prod.mk.injEq] at e
        obtain ⟨_, hG⟩ := e
        cases G₁ <;> simp [Goal.ren] at hG
        cases s₁
  | yield _ =>
    cases h₂ with
    | step s₂ =>
      cases Ξ₂ with
      | nil => cases s₂
      | cons b₂ R₂ =>
        obtain ⟨⟨π, e⟩, _⟩ := hv
        rw [e] at s₂
        simp only [Branch.ren, Goal.ren] at s₂
        cases s₂
    | yield hη' =>
      rename_i r Ξ η hη r' Ξ' η'
      obtain ⟨⟨π, e⟩, hR⟩ := hv
      simp only [Branch.ren, Prod.mk.injEq] at e
      obtain ⟨hr', _⟩ := e
      -- An answer is ground (Lemma 5(d)), so the renaming leaves it alone.
      have hg := (lemma5_d_answer (hw₁ _ (List.mem_cons.mpr (Or.inl rfl)))).1
      have hrr : r' = r := by
        rw [hr']
        exact Term.map_ren_fixed π (fun y hy => absurd hy (hg y))
      subst hrr
      refine ⟨hR, ?_⟩
      show Y₁ ++ [η] = Y₂ ++ [η']
      rw [hY, lemma6_b_answer hg hη hη']

/-- **Lemma 6(b)** (search determinism, answers). Two traversals of a realized query from
its root, of the same number of steps, have variant stacks and the same answer
substitutions, step for step: the sequence `Y` of the reference traversal is determined
uniquely, not merely up to `≐`. -/
theorem lemma6_b (hP : P.Ok) (hcv : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs)
    (hI : P.InterpGround) {Δ : NCtx} {p : PredSym} {ū : List Term} {τs : List Ty}
    (hroot : WellModed P.D Δ ū τs (rootBranch p ū)) {n : Nat} {c₁ c₂ : IterCfg}
    (h₁ : StarN (DStep P ū) ([rootBranch p ū], []) n c₁)
    (h₂ : StarN (DStep P ū) ([rootBranch p ū], []) n c₂) :
    Stack.Variant c₁.1 c₂.1 ∧ c₁.2 = c₂.2 := by
  induction h₁ generalizing c₂ with
  | refl => cases h₂; exact ⟨Stack.Variant.refl _, rfl⟩
  | @tail n b c hab hbc ih =>
    cases h₂ with
    | @tail _ b' _ hab' hbc' =>
      obtain ⟨hv, hY⟩ := ih hab'
      obtain ⟨Ξ₁, Y₁⟩ := b
      obtain ⟨Ξ₂, Y₂⟩ := b'
      exact DStep.det hP hcv hI hv hY (Trav.inv' hP hroot hab.star).1
        (Trav.inv' hP hroot hab'.star).1 hbc hbc'

end Det

end StreamLog
