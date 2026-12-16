/-
StreamLog v0.10.1, §4.2: **Lemma 10(d), types are not observed**, for the
pure search (§3.4).

"The transitions of a state are determined by the state alone: no rule of §3
has a premise about a type, about an instance or about the type written in a
binder. Two variants of a clause at different instances differ only in those
written types."

The *erasure* of a goal (`Goal.erase`) replaces every type written in a binder
by `int` and every instance recorded at a call by the identity, so two goals
with the same erasure differ only in written types and instances.

* `Goal.erase_tsubst`: two variants of a clause at different instances, `Gσ`
  and `Gσ'`, have the same erasure.
* `sstep_erase`: a search step of a stack can be matched, step for step, by
  every stack with the same erasure, with results of the same erasure;
  `dstep_erase` the same for the reference traversal, with the same answer
  substitutions. The hypothesis on the program is that the variants at two
  instances of one predicate differ only in written types
  (`VariantsUniform`), which holds for variants of the form `Gσ`.
* `trav_erase`: hence the reference traversal of a query `p(ū)` yields the
  same answer substitutions whichever instance of `p` the query is typed at;
  the outcome of `once`, `if` and `all` depends on the answers only.

S-BUILTIN uses the completions `C_b(v̄)`, which are a function of the input
values (`Program.completions`) and carry no instance: (B4) and R29.

The same simulation for the rules of §3.3 to §3.6 (`LStep`, `TStep`, `Step`)
with procedure variants, and for finite executions, is `ObserveProc`.
-/
import StreamLog.Dynamic
import StreamLog.RegressionTP

namespace StreamLog

/-! ### Erasure -/


/-- Every written type replaced by `int`, every recorded instance by the
identity. -/
def Goal.erase : Goal → Goal
  | .nil => .nil
  | .unify t₁ t₂ G => .unify t₁ t₂ G.erase
  | .call p ū G => .call p.erase ū G.erase
  | .ex x _ G => .ex x (.base .int) G.erase
  | .neg p ū G => .neg p.erase ū G.erase
  | .agg k d zs p ū G => .agg k d (zs.map fun z => (z.1, .base .int)) p.erase ū G.erase

def Branch.erase (b : Branch) : Branch := (b.1, b.2.erase)

def Stack.erase (Ξ : Stack) : Stack := Ξ.map Branch.erase

/-- A list of clause variants with every goal erased. -/
def Variants.erase (cs : List (List Var × Goal)) : List (List Var × Goal) :=
  cs.map (fun c => (c.1, c.2.erase))

/-- **Lemma 10(d), variants.** Two variants of a goal at different instances
differ only in written types and instances. -/
theorem Goal.erase_tsubst (σ : Inst) : ∀ G : Goal, (G.tsubst σ).erase = G.erase
  | .nil => rfl
  | .unify t₁ t₂ G => by
    show Goal.unify t₁ t₂ (G.tsubst σ).erase = _
    rw [Goal.erase_tsubst σ G]; rfl
  | .call p ū G => by
    show Goal.call (p.tsubst σ).erase ū (G.tsubst σ).erase = _
    rw [Goal.erase_tsubst σ G]
    cases p <;> rfl
  | .ex x τ G => by
    show Goal.ex x (.base .int) (G.tsubst σ).erase = _
    rw [Goal.erase_tsubst σ G]; rfl
  | .neg p ū G => by
    show Goal.neg (p.tsubst σ).erase ū (G.tsubst σ).erase = _
    rw [Goal.erase_tsubst σ G]
    cases p <;> rfl
  | .agg k d zs p ū G => by
    show Goal.agg k d ((zs.map fun z => (z.1, z.2.isubst σ)).map fun z => (z.1, .base .int))
      (p.tsubst σ).erase ū (G.tsubst σ).erase = _
    rw [Goal.erase_tsubst σ G, List.map_map]
    cases p <;> rfl

theorem Goal.erase_subst : ∀ (G : Goal) (θ : Subst), (G.subst θ).erase = G.erase.subst θ
  | .nil, _ => rfl
  | .unify t₁ t₂ G, θ => by
    show Goal.unify _ _ (G.subst θ).erase = Goal.unify _ _ (G.erase.subst θ)
    rw [Goal.erase_subst G θ]
  | .call p ū G, θ => by
    show Goal.call _ _ (G.subst θ).erase = Goal.call _ _ (G.erase.subst θ)
    rw [Goal.erase_subst G θ]
  | .ex x τ G, θ => by
    show Goal.ex x _ (G.subst (θ.erase x)).erase = Goal.ex x _ (G.erase.subst (θ.erase x))
    rw [Goal.erase_subst G (θ.erase x)]
  | .neg p ū G, θ => by
    show Goal.neg _ _ (G.subst θ).erase = Goal.neg _ _ (G.erase.subst θ)
    rw [Goal.erase_subst G θ]
  | .agg k d zs p ū G, θ => by
    have hf : (zs.map fun z => (z.1, Ty.base .int)).map Prod.fst = zs.map Prod.fst := by
      rw [List.map_map]; rfl
    show Goal.agg k (d.subst θ) _ p.erase (Term.substL (θ.eraseL (zs.map Prod.fst)) ū)
        (G.subst θ).erase =
      Goal.agg k (d.subst θ) _ p.erase
        (Term.substL (θ.eraseL ((zs.map fun z => (z.1, Ty.base .int)).map Prod.fst)) ū)
        (G.erase.subst θ)
    rw [hf, Goal.erase_subst G θ]

theorem Goal.erase_thread (H : Goal) : ∀ G : Goal, (G ▹ₚ H).erase = G.erase ▹ₚ H.erase
  | .nil => rfl
  | .unify t₁ t₂ G => by
    show Goal.unify t₁ t₂ (G ▹ₚ H).erase = Goal.unify t₁ t₂ (G.erase ▹ₚ H.erase)
    rw [Goal.erase_thread H G]
  | .call p ū G => by
    show Goal.call _ ū (G ▹ₚ H).erase = Goal.call _ ū (G.erase ▹ₚ H.erase)
    rw [Goal.erase_thread H G]
  | .ex x τ G => by
    show Goal.ex x _ (G ▹ₚ H).erase = Goal.ex x _ (G.erase ▹ₚ H.erase)
    rw [Goal.erase_thread H G]
  | .neg p ū G => by
    show Goal.neg _ ū (G ▹ₚ H).erase = Goal.neg _ ū (G.erase ▹ₚ H.erase)
    rw [Goal.erase_thread H G]
  | .agg k d zs p ū G => by
    show Goal.agg k d _ _ ū (G ▹ₚ H).erase = Goal.agg k d _ _ ū (G.erase ▹ₚ H.erase)
    rw [Goal.erase_thread H G]

theorem Goal.erase_eqs (G : Goal) : ∀ (ts ws : List Term),
    (Goal.eqs ts ws G).erase = Goal.eqs ts ws G.erase
  | [], _ => rfl
  | _ :: _, [] => rfl
  | t :: ts, w :: ws => by
    show Goal.unify t w (Goal.eqs ts ws G).erase = Goal.unify t w (Goal.eqs ts ws G.erase)
    rw [Goal.erase_eqs G ts ws]

theorem Goal.vars_erase : ∀ G : Goal, G.erase.vars = G.vars
  | .nil => rfl
  | .unify t₁ t₂ G => by
    show t₁.vars ++ t₂.vars ++ G.erase.vars = t₁.vars ++ t₂.vars ++ G.vars
    rw [Goal.vars_erase G]
  | .call p ū G => by
    show Term.varsL ū ++ G.erase.vars = Term.varsL ū ++ G.vars
    rw [Goal.vars_erase G]
  | .ex x τ G => by
    show x :: G.erase.vars = x :: G.vars
    rw [Goal.vars_erase G]
  | .neg p ū G => by
    show Term.varsL ū ++ G.erase.vars = Term.varsL ū ++ G.vars
    rw [Goal.vars_erase G]
  | .agg k d zs p ū G => by
    show d.vars ++ (zs.map fun z => (z.1, Ty.base .int)).map Prod.fst ++ Term.varsL ū ++ G.erase.vars =
      d.vars ++ zs.map Prod.fst ++ Term.varsL ū ++ G.vars
    rw [Goal.vars_erase G, List.map_map]; rfl

/-! ### Inversion -/

theorem Goal.erase_eq_unify {G H : Goal} {t₁ t₂ : Term} (h : G.erase = .unify t₁ t₂ H) :
    ∃ G', G = .unify t₁ t₂ G' ∧ G'.erase = H := by
  cases G with
  | nil => cases h
  | unify a b G' =>
    simp only [Goal.erase, Goal.unify.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨G', rfl, rfl⟩
  | call => cases h
  | ex => cases h
  | neg => cases h
  | agg => cases h

theorem Goal.erase_eq_ex {G H : Goal} {x : Var} {τ : Ty} (h : G.erase = .ex x τ H) :
    ∃ τ' G', G = .ex x τ' G' ∧ G'.erase = H := by
  cases G with
  | nil => cases h
  | unify => cases h
  | call => cases h
  | ex y τ' G' =>
    simp only [Goal.erase, Goal.ex.injEq] at h
    obtain ⟨rfl, -, rfl⟩ := h
    exact ⟨τ', G', rfl, rfl⟩
  | neg => cases h
  | agg => cases h

theorem Goal.erase_eq_call {G H : Goal} {p : PredSym} {ū : List Term}
    (h : G.erase = .call p ū H) : ∃ p' G', G = .call p' ū G' ∧ p'.erase = p ∧ G'.erase = H := by
  cases G with
  | nil => cases h
  | unify => cases h
  | call p' ū' G' =>
    simp only [Goal.erase, Goal.call.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨p', G', rfl, rfl, rfl⟩
  | ex => cases h
  | neg => cases h
  | agg => cases h

theorem Goal.erase_eq_neg {G H : Goal} {p : PredSym} {ū : List Term}
    (h : G.erase = .neg p ū H) : ∃ p' G', G = .neg p' ū G' ∧ p'.erase = p ∧ G'.erase = H := by
  cases G with
  | neg p' ū' G' =>
    simp only [Goal.erase, Goal.neg.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨p', G', rfl, rfl, rfl⟩
  | nil => cases h
  | unify => cases h
  | call => cases h
  | ex => cases h
  | agg => cases h

theorem Goal.erase_eq_agg {G H : Goal} {k : AggKind} {d : Term} {zs : List (Var × Ty)}
    {p : PredSym} {ū : List Term} (h : G.erase = .agg k d zs p ū H) :
    ∃ zs' p' G', G = .agg k d zs' p' ū G' ∧ zs'.map Prod.fst = zs.map Prod.fst ∧
      p'.erase = p ∧ G'.erase = H := by
  cases G with
  | agg k' d' zs' p' ū' G' =>
    simp only [Goal.erase, Goal.agg.injEq] at h
    obtain ⟨rfl, rfl, hz, rfl, rfl, rfl⟩ := h
    refine ⟨zs', p', G', rfl, ?_, rfl, rfl⟩
    rw [← hz, List.map_map]; rfl
  | nil => cases h
  | unify => cases h
  | call => cases h
  | ex => cases h
  | neg => cases h

theorem Goal.erase_eq_nil {G : Goal} (h : G.erase = .nil) : G = .nil := by
  cases G with
  | nil => rfl
  | unify => cases h
  | call => cases h
  | ex => cases h
  | neg => cases h
  | agg => cases h

theorem PredSym.erase_eq_user {p : PredSym} {r : Ref} (h : p.erase = (PredSym.user r).erase) :
    ∃ r', p = .user r' ∧ r'.sym = r.sym := by
  cases p with
  | builtin b => cases h
  | user r' =>
    simp only [PredSym.erase, PredSym.user.injEq, Ref.plain, Ref.mk.injEq, and_true] at h
    exact ⟨r', rfl, h⟩

theorem PredSym.erase_eq_builtin {p : PredSym} {b : Sym} (h : p.erase = .builtin b) :
    p = .builtin b := by
  cases p with
  | builtin b' => cases h; rfl
  | user r => cases h

theorem Stack.erase_eq_cons {Ξ₂ Ξ : Stack} {b : Branch} (h : Stack.erase Ξ₂ = Stack.erase (b :: Ξ)) :
    ∃ G₂ Ξ₂', Ξ₂ = (b.1, G₂) :: Ξ₂' ∧ G₂.erase = b.2.erase ∧ Stack.erase Ξ₂' = Stack.erase Ξ := by
  cases Ξ₂ with
  | nil => cases h
  | cons b₂ Ξ₂' =>
    simp only [Stack.erase, List.map_cons, List.cons.injEq, Branch.erase, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨r₂, G₂⟩ := b₂
    exact ⟨G₂, Ξ₂', by rw [← h1], h2, h3⟩

/-! ### The search does not observe types -/

/-- The variants of a predicate at two instances differ only in written types
and instances: for variants of the form `Gσ`, by `Goal.erase_tsubst`. And the outcomes of
the sub-searches of S-NOT and S-AGG (v0.12) are the same at every instance, as the
traversals they stand for are (`trav_erase` for the levels below). -/
def VariantsUniform (P : Program) : Prop :=
  (∀ p p' cs, p.sym = p'.sym → P.predVariants p cs →
    ∃ cs', P.predVariants p' cs' ∧ Variants.erase cs' = Variants.erase cs) ∧
  ∀ q q' : PredSym, q.erase = q'.erase → P.negates q = P.negates q' ∧ P.collects q = P.collects q'

theorem Stack.erase_cons (b : Branch) (Ξ : Stack) :
    Stack.erase (b :: Ξ) = b.erase :: Stack.erase Ξ := rfl

theorem Stack.erase_append (Ξ Ξ' : Stack) :
    Stack.erase (Ξ ++ Ξ') = Stack.erase Ξ ++ Stack.erase Ξ' := List.map_append

/-- The successors of S-CALL, erased, depend on the variants only through
their erasure. -/
theorem erase_call_succ (r ū : List Term) (G : Goal) (cs : List (List Var × Goal)) :
    Stack.erase (cs.map (fun c => (r, (c.2 ▹ₚ G).subst (Subst.zip c.1 ū)))) =
      (Variants.erase cs).map (fun c => (r, (c.2 ▹ₚ G.erase).subst (Subst.zip c.1 ū))) := by
  simp only [Stack.erase, Variants.erase, List.map_map]
  refine List.map_congr_left (fun c _ => ?_)
  simp only [Function.comp, Branch.erase, Goal.erase_subst, Goal.erase_thread]

/-- **Lemma 10(d), search steps.** A step of a stack is matched by a step of
every stack with the same erasure, with results of the same erasure. -/
theorem sstep_erase {P : Program} (hU : VariantsUniform P) {Ξ₁ Ξ₁' Ξ₂ : Stack}
    (h : SStep P Ξ₁ Ξ₁') (he : Stack.erase Ξ₂ = Stack.erase Ξ₁) :
    ∃ Ξ₂', SStep P Ξ₂ Ξ₂' ∧ Stack.erase Ξ₂' = Stack.erase Ξ₁' := by
  cases h with
  | @unify r t₁ t₂ G Ξ η hη =>
    obtain ⟨G₂, Ξ₂', rfl, hG, hΞ⟩ := Stack.erase_eq_cons he
    obtain ⟨G', rfl, hG'⟩ := Goal.erase_eq_unify hG
    refine ⟨_, .unify hη, ?_⟩
    rw [Stack.erase_cons, Stack.erase_cons, hΞ]
    simp only [Branch.erase, Goal.erase_subst, hG']
  | @fail r t₁ t₂ G Ξ hf =>
    obtain ⟨G₂, Ξ₂', rfl, hG, hΞ⟩ := Stack.erase_eq_cons he
    obtain ⟨G', rfl, _⟩ := Goal.erase_eq_unify hG
    exact ⟨_, .fail hf, hΞ⟩
  | @ex r x τ G Ξ x' h₁ h₂ h₃ =>
    obtain ⟨G₂, Ξ₂', rfl, hG, hΞ⟩ := Stack.erase_eq_cons he
    obtain ⟨τ', G', rfl, hG'⟩ := Goal.erase_eq_ex hG
    have h₃' : x' ∉ G'.vars := by rw [← Goal.vars_erase, hG', Goal.vars_erase]; exact h₃
    refine ⟨_, .ex h₁ h₂ h₃', ?_⟩
    rw [Stack.erase_cons, Stack.erase_cons, hΞ]
    simp only [Branch.erase, Goal.erase_subst, hG']
  | @call r p ū G Ξ cs hv hfr =>
    obtain ⟨G₂, Ξ₂', rfl, hG, hΞ⟩ := Stack.erase_eq_cons he
    obtain ⟨p₂, G', rfl, hp, hG'⟩ := Goal.erase_eq_call hG
    obtain ⟨r₂, rfl, hs⟩ := PredSym.erase_eq_user hp
    obtain ⟨cs', hv', hcs⟩ := hU.1 p r₂ cs hs.symm hv
    have hGv : G'.vars = G.vars := by rw [← Goal.vars_erase, hG', Goal.vars_erase]
    refine ⟨_, .call hv' (fun c hc z hz => ?_), ?_⟩
    · have hm : (c.1, c.2.erase) ∈ Variants.erase cs := by
        rw [← hcs]; exact List.mem_map.mpr ⟨c, hc, rfl⟩
      obtain ⟨c₀, hc₀, e⟩ := List.mem_map.mp hm
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      have hz' : z ∈ c₀.1 ++ c₀.2.vars := by
        rw [e1, ← Goal.vars_erase c₀.2, e2, Goal.vars_erase]; exact hz
      rw [hGv]
      exact hfr c₀ hc₀ z hz'
    · rw [Stack.erase_append, Stack.erase_append, erase_call_succ, erase_call_succ, hcs, hG', hΞ]
  | @builtin r b ū G Ξ sch hb hin =>
    obtain ⟨G₂, Ξ₂', rfl, hG, hΞ⟩ := Stack.erase_eq_cons he
    obtain ⟨p₂, G', rfl, hp, hG'⟩ := Goal.erase_eq_call hG
    obtain rfl := PredSym.erase_eq_builtin hp
    refine ⟨_, .builtin hb hin, ?_⟩
    rw [Stack.erase_append, Stack.erase_append, hΞ]
    congr 1
    simp only [Stack.erase, List.map_map]
    refine List.map_congr_left (fun w _ => ?_)
    simp only [Function.comp, Branch.erase, Goal.erase_eqs, hG']
  | @notYes r q ū G Ξ h₁ h₂ =>
    obtain ⟨G₂, Ξ₂', rfl, hG, hΞ⟩ := Stack.erase_eq_cons he
    obtain ⟨q₂, G', rfl, hq, _⟩ := Goal.erase_eq_neg hG
    exact ⟨_, .notYes h₁ (by rw [(hU.2 q₂ q hq).1]; exact h₂), hΞ⟩
  | @notNo r q ū G Ξ h₁ h₂ =>
    obtain ⟨G₂, Ξ₂', rfl, hG, hΞ⟩ := Stack.erase_eq_cons he
    obtain ⟨q₂, G', rfl, hq, hG'⟩ := Goal.erase_eq_neg hG
    refine ⟨_, .notNo h₁ (by rw [(hU.2 q₂ q hq).1]; exact h₂), ?_⟩
    rw [Stack.erase_cons, Stack.erase_cons, hΞ]
    simp only [Branch.erase, hG']
  | @notDiv r q ū G Ξ h₁ h₂ =>
    obtain ⟨G₂, Ξ₂', rfl, hG, hΞ⟩ := Stack.erase_eq_cons he
    obtain ⟨q₂, G', rfl, hq, _⟩ := Goal.erase_eq_neg hG
    exact ⟨_, .notDiv h₁ (by rw [(hU.2 q₂ q hq).1]; exact h₂), he⟩
  | @aggVal r k d zs p ū G Ξ S v h₁ h₂ h₃ h₄ =>
    obtain ⟨G₂, Ξ₂', rfl, hG, hΞ⟩ := Stack.erase_eq_cons he
    obtain ⟨zs₂, p₂, G', rfl, hz, hp, hG'⟩ := Goal.erase_eq_agg hG
    have hz' : zs₂.map Prod.fst = zs.map Prod.fst := by
      rw [hz, List.map_map]; rfl
    have hl : zs₂.length = zs.length := by simpa using congrArg List.length hz'
    refine ⟨_, .aggVal (by rw [hz']; exact h₁) (by rw [(hU.2 p₂ p hp).2, hz', hl]; exact h₂) h₃ h₄, ?_⟩
    rw [Stack.erase_cons, Stack.erase_cons, hΞ]
    simp only [Branch.erase, Goal.erase, hG']
  | @aggNone r k d zs p ū G Ξ S h₁ h₂ h₃ =>
    obtain ⟨G₂, Ξ₂', rfl, hG, hΞ⟩ := Stack.erase_eq_cons he
    obtain ⟨zs₂, p₂, G', rfl, hz, hp, _⟩ := Goal.erase_eq_agg hG
    have hz' : zs₂.map Prod.fst = zs.map Prod.fst := by
      rw [hz, List.map_map]; rfl
    have hl : zs₂.length = zs.length := by simpa using congrArg List.length hz'
    exact ⟨_, .aggNone (by rw [hz']; exact h₁) (by rw [(hU.2 p₂ p hp).2, hz', hl]; exact h₂) h₃, hΞ⟩
  | @aggDiv r k d zs p ū G Ξ h₁ h₂ =>
    obtain ⟨G₂, Ξ₂', rfl, hG, hΞ⟩ := Stack.erase_eq_cons he
    obtain ⟨zs₂, p₂, G', rfl, hz, hp, _⟩ := Goal.erase_eq_agg hG
    have hz' : zs₂.map Prod.fst = zs.map Prod.fst := by
      rw [hz, List.map_map]; rfl
    have hl : zs₂.length = zs.length := by simpa using congrArg List.length hz'
    exact ⟨_, .aggDiv (by rw [hz']; exact h₁) (by rw [(hU.2 p₂ p hp).2, hz', hl]; exact h₂), he⟩

/-- The same for the reference traversal: the answer substitutions are the
same. -/
theorem dstep_erase {P : Program} (hU : VariantsUniform P) {ū : List Term}
    {c₁ c₁' : IterCfg} {Ξ₂ : Stack} (h : DStep P ū c₁ c₁') (he : Stack.erase Ξ₂ = Stack.erase c₁.1) :
    ∃ Ξ₂', DStep P ū (Ξ₂, c₁.2) (Ξ₂', c₁'.2) ∧ Stack.erase Ξ₂' = Stack.erase c₁'.1 := by
  cases h with
  | step hs =>
    obtain ⟨Ξ₂', hs', he'⟩ := sstep_erase hU hs he
    exact ⟨Ξ₂', .step hs', he'⟩
  | yield hη =>
    obtain ⟨G₂, Ξ₂', rfl, hG, hΞ⟩ := Stack.erase_eq_cons he
    obtain rfl := Goal.erase_eq_nil hG
    exact ⟨Ξ₂', .yield hη, hΞ⟩

/-- **Lemma 10(d), traversal.** The reference traversal of `p(ū)` reaches,
step for step, configurations with the same answer substitutions whichever
instance of `p` the query is typed at. -/
theorem trav_erase {P : Program} (hU : VariantsUniform P) {p p' : Ref} {ū : List Term}
    (hs : p.sym = p'.sym) {c : IterCfg} (h : Trav P (.user p) ū c) :
    ∃ c', Trav P (.user p') ū c' ∧ Stack.erase c'.1 = Stack.erase c.1 ∧ c'.2 = c.2 := by
  unfold Trav at h ⊢
  induction h with
  | refl =>
    refine ⟨_, .refl, ?_, rfl⟩
    simp only [Stack.erase, List.map_cons, List.map_nil, Branch.erase, rootBranch, Goal.erase,
      PredSym.erase, hs]
  | tail _ hstep ih =>
    obtain ⟨⟨Ξ', Y'⟩, hc', he, hY⟩ := ih
    obtain ⟨Ξ₂', hs', he'⟩ := dstep_erase hU hstep he
    cases hY
    exact ⟨_, .tail hc' hs', he', rfl⟩

/-- The fixture of `RegressionTP.lean`, whose variants are the clauses of
`len` at the instance of the call, satisfies `VariantsUniform`; so the
traversal of `len(ū)` has the same answers at every instance (`trav_erase`). -/
theorem FxT.pt_uniform : VariantsUniform FxT.Pt := by
  refine ⟨?_, fun _ _ _ => ⟨rfl, rfl⟩⟩
  rintro p p' cs hs ⟨hp, rfl⟩
  refine ⟨_, ⟨by rw [← hs]; exact hp, rfl⟩, ?_⟩
  simp [Variants.erase, Goal.erase_tsubst]

end StreamLog
