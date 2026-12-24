/-
StreamLog v0.13.12, §3.6 and §4.2: **Lemma 7(a): `ext(p)(V̄)` is computed bottom-up, component by
component, in finitely many rounds**.

* `Insts P cls r`: `Inst(p[V̄])`, the relation instances reachable from `r = p[V̄]` through *uses*;
  `insts_finite`: they are finitely many.
* `IsComponent`: a strongly connected component of `Inst(p[V̄])`.
* `Eval P cls r Cs E`: **a state of the evaluation** of §3.6. The components `Cs` are done, the
  last one first, and `E` holds their atoms. A step takes a component that is not done and that
  uses, outside itself, only instances of components that are done; it applies `T_C` to the empty
  set until a round adds nothing, and adds the atoms of the last round to `E`.
* `eval_model`: in every state of every evaluation, `E` holds exactly the atoms of the perfect
  model at the instances of the components that are done, whatever the order was.
* `eval_step`: while an instance is not done there is a next step, so an evaluation never gets
  stuck; `eval_complete`: every state extends to one where all components are done.
* **`lemma7_a_rounds_v13`**: there is a complete evaluation, and the atoms of `p[V̄]` in every
  complete evaluation are `ext(p)(V̄)`.
* `lemma7_b_rounds_v13`: at every instance of `Inst(p[V̄])` and in every world, a complete
  evaluation has exactly the atoms of the perfect model.

Not stated in Lean: that `ext(p)(V̄)` is *computable*. `Eval` is the procedure of §3.6 with each
component's finite number of rounds, but the sets of atoms are propositions, and a statement about
computability would need a model of computation for the orders and the built-ins of `P`.
-/
import StreamLog.Rounds13

namespace StreamLog

/-! ### Components of a finite graph -/

section Graph

variable {α : Type} {U : α → α → Prop} {r : α}

/-- `C` is a strongly connected component of the part of `U` that `r` reaches. -/
def IsScc (U : α → α → Prop) (r : α) (C : α → Prop) : Prop :=
  ∃ x, Star U r x ∧ ∀ y, C y ↔ Star U x y ∧ Star U y x

theorem countP_le {p q : α → Bool} : ∀ {L : List α}, (∀ a, a ∈ L → p a = true → q a = true) →
    L.countP p ≤ L.countP q := fun h => List.countP_mono_left h

theorem countP_lt {p q : α → Bool} : ∀ {L : List α} {x : α},
    (∀ a, a ∈ L → p a = true → q a = true) → x ∈ L → q x = true → p x = false →
    L.countP p < L.countP q
  | a :: L, x, h, hx, hq, hp => by
    have hle := countP_le (p := p) (q := q) (L := L) fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [List.countP_cons, List.countP_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · simp only [hq, hp, ite_true, Bool.false_eq_true, ite_false]; omega
    · have ih := countP_lt (fun b hb => h b (List.mem_cons_of_mem _ hb)) hx hq hp
      have ha := h a List.mem_cons_self
      by_cases hpa : p a = true
      · simp only [hpa, ha hpa, ite_true]; omega
      · simp only [hpa, Bool.false_eq_true, ite_false]; omega

open Classical in
/-- **In a finite graph a node that is not done has below it one that is not done and uses only
its own component and nodes that are done.** -/
theorem exists_next {L : List α} (hL : ∀ x, Star U r x → x ∈ L) {done : α → Prop} :
    ∀ n x, L.countP (fun y => decide (Star U x y)) ≤ n → Star U r x → ¬ done x →
      ∃ x', Star U r x' ∧ ¬ done x' ∧
        ∀ y z, Star U x' y → Star U y x' → U y z → Star U z x' ∨ done z := by
  intro n
  induction n with
  | zero =>
    intro x hc hx _
    have : 0 < L.countP (fun y => decide (Star U x y)) :=
      List.countP_pos_iff.2 ⟨x, hL x hx, by simp [Star.refl]⟩
    omega
  | succ n ih =>
    intro x hc hx hd
    by_cases h : ∃ z, Star U x z ∧ ¬ Star U z x ∧ ¬ done z
    · obtain ⟨z, hxz, hzx, hz⟩ := h
      refine ih z ?_ (hx.trans hxz) hz
      have := countP_lt (L := L) (x := x) (p := fun y => decide (Star U z y))
        (q := fun y => decide (Star U x y))
        (fun a _ ha => by simp only [decide_eq_true_eq] at ha ⊢; exact hxz.trans ha)
        (hL x hx) (by simp [Star.refl]) (by simp [hzx])
      omega
    · refine ⟨x, hx, hd, fun y z hxy _ hyz => ?_⟩
      by_cases hzx : Star U z x
      · exact .inl hzx
      · exact .inr (Classical.byContradiction fun hz => h ⟨z, hxy.tail hyz, hzx, hz⟩)

end Graph

/-! ### The evaluation -/

/-- `Inst(r)` (§3.6): the relation instances reachable from `r` through *uses*. -/
def Insts (P : Program) (cls : Sym → List (List Var × Goal)) (r : RInst) (x : RInst) : Prop :=
  Star (Uses P cls) r x

/-- A **component** (§3.6): a strongly connected component of `Inst(r)`. -/
def IsComponent (P : Program) (cls : Sym → List (List Var × Goal)) (r : RInst)
    (C : RInst → Prop) : Prop := IsScc (Uses P cls) r C

/-- **The evaluation of `Inst(r)`** (§3.6), component by component. `Eval P cls r Cs E`: the
components `Cs` are done, and `E` holds their atoms. -/
inductive Eval (P : Program) (cls : Sym → List (List Var × Goal)) (r : RInst) :
    List (RInst → Prop) → AtomSet → Prop where
  /-- Nothing is done. -/
  | start : Eval P cls r [] (fun _ _ => False)
  /-- A component that comes after those it uses: `n` rounds from the empty set, of which the
  next one adds nothing. -/
  | comp {Cs : List (RInst → Prop)} {E : AtomSet} {C : RInst → Prop} {n : Nat} :
      Eval P cls r Cs E → IsComponent P cls r C →
      (∀ C', C' ∈ Cs → ∀ x, C' x → ¬ C x) →
      (∀ x y, C x → Uses P cls x y → C y ∨ ∃ C', C' ∈ Cs ∧ C' y) →
      (∀ q vs, rounds P cls C E (n + 1) q vs → rounds P cls C E n q vs) →
      Eval P cls r (C :: Cs) (fun q vs => E q vs ∨ rounds P cls C E n q vs)

/-- All components are done. -/
def AllDone (P : Program) (cls : Sym → List (List Var × Goal)) (r : RInst)
    (Cs : List (RInst → Prop)) : Prop := ∀ x, Insts P cls r x → ∃ C, C ∈ Cs ∧ C x

section Evaluation

variable {P : Program} {cls : Sym → List (List Var × Goal)} {ℓ : Sym → Nat} {p : Sym}
  {r : RInst} {Cs : List (RInst → Prop)} {E : AtomSet}

theorem Insts.good (hP : P.Standing13 cls ℓ) (he : P.D.gpuEligible p)
    (hr : r.Good P cls p) {x : RInst} (h : Insts P cls r x) : x.Good P cls p := by
  induction h with
  | refl => exact hr
  | tail _ hu ih => exact Uses.good hP he ih hu

/-- The relation arguments of the instances are those of `r` (§3.6: "every `W̄` that occurs
consists of components of `V̄`"). -/
theorem Insts.args (hP : P.Standing13 cls ℓ) (he : P.D.gpuEligible p)
    (hr : r.Good P cls p) {x : RInst} (h : Insts P cls r x) : ∀ w, w ∈ x.2 → w ∈ r.2 := by
  induction h with
  | refl => exact fun _ h => h
  | @tail x y hx hu ih =>
    intro w hw
    have hg := Insts.good hP he hr hx
    obtain ⟨sig, c, q, ū, hsig, hc, ha, _, hy₂⟩ := hu
    rw [hy₂, Decls.relArgs_substL, Term.substL_eq_map] at hw
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hw
    obtain ⟨z, hz, rfl⟩ := hP.relFlat he _ hg.reach sig c q ū hsig hc ha u hu
    obtain ⟨sig₂, h₂, hW⟩ := hg.typed
    rw [hsig] at h₂; cases h₂
    have hcok := hP.clauses.pred _ sig hsig c hc
    have hlen : (relParams sig c.1).length = x.2.length := by
      rw [hW.length]
      exact pick_length .inp _ _ _ (by rw [hcok.arity, List.length_map])
    obtain ⟨w', hw'⟩ := Option.ne_none_iff_exists'.1 (Subst.zip_ne_none hlen hz)
    refine ih _ ?_
    show (Subst.zip (relParams sig c.1) x.2).app z ∈ x.2
    rw [Subst.app_of_some hw']
    exact Subst.zip_mem _ _ hw'

/-- The predicates that a goal calls are finitely many. -/
theorem Goal.calls_finite : ∀ G : Goal, ∃ l : List Sym, ∀ q, G.Calls q → q ∈ l
  | .nil => ⟨[], fun _ h => h.elim⟩
  | .unify _ _ G => Goal.calls_finite G
  | .ex _ _ G => Goal.calls_finite G
  | .call (.builtin _) _ G => Goal.calls_finite G
  | .neg (.builtin _) _ G => Goal.calls_finite G
  | .agg _ _ _ (.builtin _) _ G => Goal.calls_finite G
  | .call (.user r) _ G | .neg (.user r) _ G | .agg _ _ _ (.user r) _ G => by
    obtain ⟨l, hl⟩ := Goal.calls_finite G
    exact ⟨r.sym :: l, fun q h => h.elim (fun e => e ▸ List.mem_cons_self)
      (fun h => List.mem_cons_of_mem _ (hl q h))⟩

/-- Finitely many predicates are reachable. -/
theorem preach_finite (hf : ∃ l : List Sym, ∀ q, cls q ≠ [] → q ∈ l) (p : Sym) :
    ∃ l : List Sym, ∀ q, PReach cls p q → q ∈ l := by
  obtain ⟨l, hl⟩ := hf
  obtain ⟨L, hL⟩ := list_union (R := fun q q' => ∃ c, c ∈ cls q ∧ c.2.Calls q') l fun q _ => by
    obtain ⟨L, hL⟩ := list_union (R := fun (c : List Var × Goal) q' => c.2.Calls q') (cls q)
      fun c _ => Goal.calls_finite c.2
    exact ⟨L, fun q' ⟨c, hc, h⟩ => hL c hc q' h⟩
  refine ⟨p :: L, fun q hq => ?_⟩
  cases hq with
  | refl => exact List.mem_cons_self
  | step _ hc h => exact List.mem_cons_of_mem _ (hL _ (hl _ (List.ne_nil_of_mem hc)) _ ⟨_, hc, h⟩)

/-- **`Inst(p[V̄])` is finite** (§3.6). -/
theorem insts_finite (hP : P.Standing13 cls ℓ) (he : P.D.gpuEligible p)
    (hr : r.Good P cls p) : ∃ L : List RInst, ∀ x, Insts P cls r x → x ∈ L := by
  obtain ⟨l, hl⟩ := preach_finite hP.finite p
  obtain ⟨L, hL⟩ := list_union (R := fun q (x : RInst) => x.1 = q ∧ Insts P cls r x) l
    fun q _ => by
      cases hs : P.D.predSig q with
      | none =>
        refine ⟨[], fun x ⟨hq, hx⟩ => ?_⟩
        obtain ⟨sig, hsig, _⟩ := (Insts.good hP he hr hx).typed
        rw [hq, hs] at hsig; cases hsig
      | some sig =>
        refine ⟨(tuples r.2 (pick .inp (sig.map Prod.fst) (sig.map Prod.snd)).length).map (q, ·),
          fun x ⟨hq, hx⟩ => ?_⟩
        obtain ⟨sig', hsig, hW⟩ := (Insts.good hP he hr hx).typed
        rw [hq, hs] at hsig; cases hsig
        rw [← hW.length]
        exact List.mem_map.2 ⟨x.2, mem_tuples (Insts.args hP he hr hx), by rw [← hq]⟩
  exact ⟨L, fun x hx => hL x.1 (hl _ (Insts.good hP he hr hx).reach) x ⟨rfl, hx⟩⟩

theorem Insts.level (hs : Stratified cls ℓ) {x y : RInst} (h : Star (Uses P cls) x y) :
    ℓ y.1 ≤ ℓ x.1 := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ hu ih => exact Nat.le_trans (hu.level hs) ih

/-- A component is as the rounds need it. -/
theorem IsComponent.ok (hP : P.Standing13 cls ℓ) (he : P.D.gpuEligible p)
    (hr : r.Good P cls p) {C : RInst → Prop}
    (h : IsComponent P cls r C) : CompOk P cls ℓ p C := by
  obtain ⟨x₀, hx₀, hC⟩ := h
  refine ⟨fun x hx => Insts.good hP he hr (hx₀.trans ((hC x).1 hx).1), fun x y hx hy => ?_⟩
  exact Insts.level hP.strat (((hC y).1 hy).2.trans ((hC x).1 hx).1)

theorem IsComponent.insts {C : RInst → Prop} (h : IsComponent P cls r C) {x : RInst} (hx : C x) :
    Insts P cls r x := by
  obtain ⟨x₀, hx₀, hC⟩ := h
  exact hx₀.trans ((hC x).1 hx).1

/-- **In every state of the evaluation `E` holds the atoms of the perfect model** at the instances
of the components that are done, and no others. -/
theorem eval_model (hP : P.Standing13 cls ℓ) (he : P.D.gpuEligible p)
    (hr : r.Good P cls p) (h : Eval P cls r Cs E) (q : Sym) (vs : List Term) :
    E q vs ↔ (∃ C, C ∈ Cs ∧ C (P.D.instOf q vs)) ∧
      PerfectModel P cls NCtx.empty ℓ ⟨q, Inst.id⟩ vs := by
  induction h generalizing q vs with
  | start => exact ⟨fun h => h.elim, fun ⟨⟨_, h, _⟩, _⟩ => absurd h List.not_mem_nil⟩
  | @comp Cs E C n _ hC _ hafter hn ih =>
    have hE : EnvOk P cls ℓ C E := fun x q vs hx hU hnC =>
      (ih q vs).trans (and_iff_right ((hafter x _ hx hU).resolve_left hnC))
    have hfix := rounds_fixpoint hP he (hC.ok hP he hr) hE hn q vs
    constructor
    · rintro (h | h)
      · obtain ⟨⟨C', hC', hx⟩, hm⟩ := (ih q vs).1 h
        exact ⟨⟨C', List.mem_cons_of_mem _ hC', hx⟩, hm⟩
      · obtain ⟨hx, hm⟩ := hfix.1 h
        exact ⟨⟨C, List.mem_cons_self, hx⟩, hm⟩
    · rintro ⟨⟨C', hC', hx⟩, hm⟩
      rcases List.mem_cons.1 hC' with rfl | hC'
      · exact .inr (hfix.2 ⟨hx, hm⟩)
      · exact .inl ((ih q vs).2 ⟨⟨C', hC', hx⟩, hm⟩)

theorem Eval.comps (h : Eval P cls r Cs E) : ∀ C, C ∈ Cs → IsComponent P cls r C := by
  induction h with
  | start => exact fun _ h => absurd h List.not_mem_nil
  | comp _ hC _ _ _ ih =>
    intro C' hC'
    rcases List.mem_cons.1 hC' with rfl | hC'
    · exact hC
    · exact ih C' hC'

/-- **The evaluation never gets stuck**: while an instance is not done, some component can be
taken next, and its rounds end. It contains an instance that was not done. -/
theorem eval_step (hP : P.Standing13 cls ℓ) (he : P.D.gpuEligible p)
    (hr : r.Good P cls p) (h : Eval P cls r Cs E) {x : RInst} (hx : Insts P cls r x)
    (hnd : ¬ ∃ C, C ∈ Cs ∧ C x) :
    ∃ C n x', Insts P cls r x' ∧ C x' ∧ (¬ ∃ C, C ∈ Cs ∧ C x') ∧
      Eval P cls r (C :: Cs) (fun q vs => E q vs ∨ rounds P cls C E n q vs) := by
  obtain ⟨L, hL⟩ := insts_finite hP he hr
  obtain ⟨x', hx', hnd', hnext⟩ := exists_next (U := Uses P cls) (r := r) hL
    (done := fun x => ∃ C, C ∈ Cs ∧ C x) _ x (Nat.le_refl _) hx hnd
  let C : RInst → Prop := fun y => Star (Uses P cls) x' y ∧ Star (Uses P cls) y x'
  have hC : IsComponent P cls r C := ⟨x', hx', fun _ => Iff.rfl⟩
  have hafter : ∀ y z, C y → Uses P cls y z → C z ∨ ∃ C', C' ∈ Cs ∧ C' z := fun y z hy hU =>
    (hnext y z hy.1 hy.2 hU).imp (fun h => ⟨hy.1.tail hU, h⟩) id
  have hE : EnvOk P cls ℓ C E := fun y q vs hy hU hnC =>
    (eval_model hP he hr h q vs).trans (and_iff_right ((hafter y _ hy hU).resolve_left hnC))
  obtain ⟨n, hn⟩ := rounds_stable hP he (hC.ok hP he hr) hE
    (fun y hy => hL y (hC.insts hy))
  refine ⟨C, n, x', hx', ⟨.refl, .refl⟩, hnd', .comp h hC ?_ hafter (fun q vs => hn (n + 1) q vs)⟩
  intro C' hC' y hy hy'
  obtain ⟨x₀, _, h₀⟩ := h.comps C' hC'
  have hy₀ := (h₀ y).1 hy
  exact hnd' ⟨C', hC', (h₀ x').2 ⟨hy₀.1.trans hy'.2, hy'.1.trans hy₀.2⟩⟩

open Classical in
/-- **Every state of the evaluation extends to a complete one**, in finitely many steps. -/
theorem eval_complete (hP : P.Standing13 cls ℓ) (he : P.D.gpuEligible p)
    (hr : r.Good P cls p) (h : Eval P cls r Cs E) :
    ∃ Cs' E', Eval P cls r (Cs' ++ Cs) E' ∧ AllDone P cls r (Cs' ++ Cs) := by
  obtain ⟨L, hL⟩ := insts_finite hP he hr
  have key : ∀ n Cs E, Eval P cls r Cs E →
      L.countP (fun x => decide (¬ ∃ C, C ∈ Cs ∧ C x)) ≤ n →
      ∃ Cs' E', Eval P cls r (Cs' ++ Cs) E' ∧ AllDone P cls r (Cs' ++ Cs) := by
    intro n
    induction n with
    | zero =>
      intro Cs E h hc
      refine ⟨[], E, h, fun x hx => Classical.byContradiction fun hnd => ?_⟩
      have : 0 < L.countP (fun x => decide (¬ ∃ C, C ∈ Cs ∧ C x)) :=
        List.countP_pos_iff.2 ⟨x, hL x hx, by simpa using hnd⟩
      omega
    | succ n ih =>
      intro Cs E h hc
      by_cases hd : AllDone P cls r Cs
      · exact ⟨[], E, h, hd⟩
      · obtain ⟨x, hx⟩ := Classical.not_forall.1 hd
        obtain ⟨hx, hnd⟩ := Classical.not_imp.1 hx
        obtain ⟨C, m, x', hx', hCx, hnd', h'⟩ := eval_step hP he hr h hx hnd
        obtain ⟨Cs', E', h₁, h₂⟩ := ih (C :: Cs) _ h' (by
          have := countP_lt (L := L) (x := x')
            (p := fun x => decide (¬ ∃ C', C' ∈ C :: Cs ∧ C' x))
            (q := fun x => decide (¬ ∃ C', C' ∈ Cs ∧ C' x))
            (fun a _ ha => by
              simp only [decide_eq_true_eq] at ha ⊢
              exact fun ⟨C', hC', h⟩ => ha ⟨C', List.mem_cons_of_mem _ hC', h⟩)
            (hL x' hx') (by simpa using hnd')
            (by
              simp only [decide_eq_false_iff_not, Classical.not_not]
              exact ⟨C, List.mem_cons_self, hCx⟩)
          omega)
        exact ⟨Cs' ++ [C], E', by simpa using h₁, by simpa using h₂⟩
  exact key _ Cs E h (Nat.le_refl _)

/-- **Lemma 7(a), the rounds** (§3.6, §4.2). Let `p` be eligible and `V̄` values of the types of
its relation positions. The components of `Inst(p[V̄])` can be taken in an order in which each
comes after those it uses, each with finitely many rounds of `T_C` from the empty set, until all
are done; and whatever the order and the numbers of rounds, the atoms of `p[V̄]` that such an
evaluation has found are exactly `ext(p)(V̄)`. -/
theorem lemma7_a_rounds_v13 (hP : P.Standing13 cls ℓ) (he : P.D.gpuEligible p)
    {V : List Term} (hV : RInst.Typed P.D (p, V)) :
    (∃ Cs E, Eval P cls (p, V) Cs E ∧ AllDone P cls (p, V) Cs) ∧
    ∀ Cs E, Eval P cls (p, V) Cs E → AllDone P cls (p, V) Cs →
      ∀ ā, P.D.relArgs p ā = V → (E p ā ↔ P.ExtOf cls ℓ p ā) := by
  have hr : RInst.Good P cls p (p, V) := ⟨.refl, hV⟩
  constructor
  · obtain ⟨Cs, E, h, hd⟩ := eval_complete hP he hr .start
    exact ⟨Cs ++ [], E, h, hd⟩
  · intro Cs E h hd ā hā
    have hi : P.D.instOf p ā = (p, V) := by rw [← hā]; rfl
    rw [eval_model hP he hr h p ā, hi]
    obtain ⟨sig, hsig, hW⟩ := hV
    have hsig' : P.D.predSig p = some sig := hsig
    constructor
    · rintro ⟨_, hm⟩
      obtain ⟨c, σ, hc, _, hv, _⟩ := modelAt_inv (P := P.withModel _) hP.clauses.withModel hsig'
        ((PerfectModel.fixpoint hP.strat _ _).1 hm)
      have hl : ā.length = sig.length := by
        rw [← hv, List.length_map]; exact (hP.clauses.pred _ sig hsig' c hc).arity
      refine ⟨he, sig, hsig', hl, inpVW_of_pick hl ?_, hm⟩
      rw [← Decls.relArgs_eq hsig', hā]
      exact hW
    · rintro ⟨_, _, _, _, _, hm⟩
      exact ⟨hd _ .refl, hm⟩

/-- **Lemma 7(b), for what the evaluation computes**: at every relation instance of `Inst(p[V̄])`
and in every world `Δ`, a complete evaluation has exactly the atoms of the perfect model. The
arguments at the output positions may be any terms, names included; those at the relation positions
are the ones of the instance. -/
theorem lemma7_b_rounds_v13 (hP : P.Standing13 cls ℓ) (he : P.D.gpuEligible p)
    (hr : r.Good P cls p) (h : Eval P cls r Cs E)
    (hd : AllDone P cls r Cs) (Δ : NCtx) {q : Sym} {sig : List (IO × Ty)} {vs : List Term}
    (hsig : P.D.predSig q = some sig) (hl : vs.length = sig.length)
    (hi : Insts P cls r (P.D.instOf q vs)) :
    E q vs ↔ PerfectModel P cls Δ ℓ ⟨q, Inst.id⟩ vs := by
  obtain ⟨ρ, F⟩ := hP.flat _ he
  have hg := Insts.good hP he hr hi
  obtain ⟨sig₁, h₁, hW⟩ := hg.typed
  have h₁' : P.D.predSig q = some sig₁ := h₁
  rw [hsig] at h₁'; cases h₁'
  have hin : InpVW P.D NCtx.empty sig vs := by
    refine inpVW_of_pick hl ?_
    have : TyL P.D NCtx.empty Ctx.empty (P.D.relArgs q vs) _ := hW
    rwa [Decls.relArgs_eq hsig] at this
  obtain ⟨sig₂, h₂, hcs⟩ := F.sig q hg.reach
  rw [hsig] at h₂; cases h₂
  rw [eval_model hP he hr h q vs, and_iff_right (hd _ hi)]
  exact (world_levels hP.clauses hP.dataWF hP.builtins hP.aggregates hP.strat
    (Δ := NCtx.empty) (Δ' := Δ) (fun _ _ h => by cases h) _ ⟨q, Inst.id⟩ sig vs
    (Nat.lt_succ_self _) ⟨sig, hsig, instSubst_id, (Schema.inst_of_closed hcs _).symm⟩
    hl hin).1.symm

end Evaluation

end StreamLog
