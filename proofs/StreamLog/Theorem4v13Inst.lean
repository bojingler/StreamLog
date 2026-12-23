/-
StreamLog v0.13.8, §4.3: Theorem 4(b) and (c) for v0.13 with the hypotheses of the
specification: the standing hypotheses on the program, and "assume one of the three states is
well-typed" (§4.1; since v0.13.8 a well-typed state is settled). `Theorem4v13` has the proofs over two facts about the
program and the query, `TreeOk` and `CollectsBulk`. Here they are discharged:

* the root of the search tree is well-moded because the designated task is typed
  (`des_query`, Lemma 5(a));
* the inputs of the query are values without names, because their types are name-free (every
  `+` position of a GPU-eligible predicate is a relation position, whose type `set(ρ)` is
  name-free, §3.6) and they are ground and typed (`HasTy.to_empty_world`);
* the search, when it ends, has collected `A_fix` (`collectsBulk_v12`: Theorem 5 of v0.12 and
  the perfect model; v0.13 changes neither clauses nor searches).

The hypotheses, `Bulk13 P cls ℓ q`:

* `clauses` (`P.OkC cls`), `variants`, `ground`, `outcomes`: the program is well-typed, its
  clause variants are exactly those of §1.7, the built-ins' interpretations are ground, and
  `std::outcome` is declared;
* `aggSet`, `aggValues`, `strat`, `subSearch`: as in v0.12 (`Theorem4v12`), about aggregates,
  stratification, and that S-NOT and S-AGG decide by the traversals of the levels below;
* `inputs`: the types at the `+` positions of `q` are name-free;
* `ext`: the bulk engine's `ext(q)` is the perfect model of the empty world at `q`, on rows of
  the column types (the backend obligation of §3.6).

`subSearch` is not an assumption about the world: the program `P.leveled ℓ`, whose outcomes
are those of its own traversals, has it (`Bulk13.leveled`, by `Outcomes`). `Theorem4v13Witness`
has a program with all hypotheses, and an instance of (b) and of (c).
-/
import StreamLog.Theorem4v13
import StreamLog.Theorem4v12
import StreamLog.Outcomes

namespace StreamLog

/-- A closed value of a name-free type is typed in the empty world. -/
theorem HasTy.to_empty_world {D : Decls} {Δ : NCtx} {Γ : Ctx} {v : Term} {τ : Ty}
    (h : HasTy D Δ Γ v τ) :
    (∀ x, x ∉ v.vars) → τ.NameFree D → HasTy D NCtx.empty Ctx.empty v τ := by
  induction h with
  | @var _ x _ _ _ => intro hv _; exact absurd (by simp [Term.vars]) (hv x)
  | const h => intro _ _; exact .const h
  | @con _ g args τs' δ targs hc hl _ ih =>
    intro hv hn
    refine .con hc hl fun p hp => ih p hp (fun x hx => ?_) ?_
    · refine hv x ?_
      simp only [Term.vars]
      exact Term.mem_varsL.2 ⟨p.1, (List.of_mem_zip hp).1, hx⟩
    · obtain ⟨τs, πs, hg, hd, hlen, _, rfl⟩ := hc
      intro hn'
      obtain ⟨τ₀, hτ₀, e⟩ := List.mem_map.1 (List.of_mem_zip hp).2
      exact hn (.data hg hd hlen hτ₀ (by rw [e]; exact hn'))
  | chan _ => intro _ hn; exact absurd .ch hn
  | fut _ => intro _ hn; exact absurd .fut hn
  | sndEnd _ => intro _ hn; exact absurd .snd hn
  | rcvEnd _ => intro _ hn; exact absurd .rcv hn
  | @set _ vs τ h hn ih =>
    intro _ _
    exact .set (fun v hv => ih v hv (fun x hx => (h v hv).vars_dom x hx rfl) hn) hn

/-- The hypotheses of Theorem 4(b) and (c) on the program and the predicate `q`. -/
structure Bulk13 (P : Program) (cls : Sym → List (List Var × Goal)) (ℓ : Sym → Nat)
    (q : Ref) : Prop where
  clauses : P.OkC cls
  variants : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs
  ground : P.InterpGround
  outcomes : P.OutcomesTyped
  aggSet : P.AggSet
  aggValues : P.AggValues
  strat : Stratified cls ℓ
  subSearch : ∀ Δ, P.SubSearchOk Δ
  eligible : GpuEligible P.D (.user q)
  inputs : ∀ sig, HasPredSig P.D (.user q) sig → ∀ e, e ∈ sig → e.1 = .inp → e.2.NameFree P.D
  ext : ∀ sig, HasPredSig P.D (.user q) sig → ∀ ā,
    TyL P.D NCtx.empty Ctx.empty ā (sig.map Prod.snd) →
      (P.bulkExt q.sym ā ↔ PerfectModel P cls NCtx.empty ℓ q ā)

/-- The hypotheses without `subSearch`: the program whose outcomes of negated calls and
aggregates are those of its traversals, level by level (§3.4), satisfies them all. -/
theorem Bulk13.leveled {P : Program} {cls : Sym → List (List Var × Goal)} {ℓ : Sym → Nat}
    {q : Ref} (hP : P.OkC cls) (hvar : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs)
    (hI : P.InterpGround) (hout : P.OutcomesTyped) (hS : P.AggSet) (hAV : P.AggValues)
    (hs : Stratified cls ℓ) (hq : GpuEligible P.D (.user q))
    (hin : ∀ sig, HasPredSig P.D (.user q) sig → ∀ e, e ∈ sig → e.1 = .inp → e.2.NameFree P.D)
    (hext : ∀ sig, HasPredSig P.D (.user q) sig → ∀ ā,
      TyL P.D NCtx.empty Ctx.empty ā (sig.map Prod.snd) →
        (P.bulkExt q.sym ā ↔ PerfectModel P cls NCtx.empty ℓ q ā)) :
    Bulk13 (P.leveled ℓ) cls ℓ q where
  clauses := Program.leveled_okC hP hI hvar hAV hs
  variants := hvar
  ground := hI
  outcomes := hout
  aggSet := hS
  aggValues := hAV
  strat := hs
  subSearch := Program.leveled_subSearchOk hP hI hvar hAV hs
  eligible := hq
  inputs := hin
  ext := fun sig h ā ht => by
    have e : PerfectModel (P.leveled ℓ) cls NCtx.empty ℓ = PerfectModel P cls NCtx.empty ℓ :=
      PerfectModel.withOutcomes _ _ _
    rw [e]
    exact hext sig h ā ht

section Inst

variable {P : Program} {cls : Sym → List (List Var × Goal)} {ℓ : Sym → Nat} {q : Ref}
  {Δ : NCtx} {S : State13} {i : Ident} {k₀ k : AllKind} {d t : Term} {ū : List Term} {Q : Proc}

/-- The query of a well-typed designated task is realized. -/
theorem des_query (h : WT13 P Δ (S.des i k₀ d t q ū Q)) :
    ∃ Γ Γ₁ : Ctx, Γ.AllU ∧ Query P.D Δ Γ (.user q) ū Γ₁ := by
  obtain ⟨Pis, hw⟩ := h
  obtain ⟨Γ, hU, hty⟩ := (hw.tasks i _ (put_T_same (S := S))).proc
  have hty' : Typed P.D VSet.empty Γ Δ (Pis i) (.act (.all k₀ d t (.user q) ū) Q) := hty
  cases hty' with
  | all hq _ _ _ _ _ _ => exact ⟨Γ, _, hU, hq⟩

/-- The search tree of the designated task satisfies the hypotheses of Theorem 5. -/
theorem des_tree (hb : Bulk13 P cls ℓ q) (h : WT13 P Δ (S.des i k₀ d t q ū Q)) :
    ∃ sig, HasPredSig P.D (.user q) sig ∧
      TreeOk P cls Δ ū (sig.map Prod.snd) (rootBranch (.user q) ū) := by
  obtain ⟨Γ, Γ₁, hU, hq⟩ := des_query h
  obtain ⟨sig, hs, hroot⟩ := lemma5_a (D := P.D) ⟨Γ, Γ₁, hU, hq⟩
  exact ⟨sig, hs, hb.clauses.ok, hb.variants, hb.ground, hroot⟩

/-- The search of the designated task collects `A_fix`. -/
theorem des_collects (hb : Bulk13 P cls ℓ q) (h : WT13 P Δ (S.des i k₀ d t q ū Q)) :
    CollectsBulk P d t q ū Q := by
  obtain ⟨Γ, Γ₁, hU, hq⟩ := des_query h
  obtain ⟨sig, hs, ha, rfl⟩ := hq
  have hroot := lemma5_a_sig (D := P.D) hU hs ha
  have hH : WellModedH P.D Δ (sig.map Prod.snd) (ū, [], .call (.user q) ū .nil) := by
    show WM P.D Δ (ū ++ ([] : List (Term × Ty)).map Prod.fst)
      (sig.map Prod.snd ++ ([] : List (Term × Ty)).map Prod.snd) (.call (.user q) ū .nil)
    simpa [rootBranch] using hroot.1
  have hinp : InpVW P.D NCtx.empty sig ū := by
    have key : ∀ {sig : List (IO × Ty)} {ū : List Term}, QArgs P.D Δ Γ sig ū →
        (∀ e, e ∈ sig → e.1 = .inp → e.2.NameFree P.D) → InpVW P.D NCtx.empty sig ū := by
      intro sig ū ha
      induction ha with
      | nil => intro _ e v hev; simp at hev
      | @cons m τ sig u ū hty hgr _ ih =>
        intro hn e v hev hm
        rw [List.zip_cons_cons, List.mem_cons] at hev
        rcases hev with e' | hev
        · cases e'
          have hv : ∀ x, x ∉ u.vars := fun x hx => by
            rw [hU.gr_closed (hgr hm)] at hx; exact absurd hx List.not_mem_nil
          exact ⟨hv, hty.to_empty_world hv (hn _ List.mem_cons_self hm)⟩
        · exact ih (fun e he => hn e (List.mem_cons_of_mem _ he)) e v hev hm
    exact key ha (hb.inputs sig hs)
  intro A hA
  exact collectsBulk_v12 (d := d) (t := t) (Q := Q) hb.clauses hb.aggSet hb.aggValues hb.strat
    (hb.subSearch Δ) ⟨hb.clauses.ok, hb.variants, hb.ground, hroot⟩ hH hs hinp (hb.ext sig hs) hA

/-- If one of the three states is well-typed, `S_all` is. -/
theorem des_good (hq : GpuEligible P.D (.user q)) (h : WT13 P Δ (S.des i k₀ d t q ū Q)) :
    Good13 P (S.des i .dfs d t q ū Q) :=
  ⟨Δ, wt_des_iff hq S i k₀ .dfs h⟩

/-- **Theorem 4(b), v0.13.** Let one of `S_all`, `S_tab`, `S_gpu` be well-typed (`k₀`
says which). If the depth-first search of the query terminates, `S_all ≈ S_tab` and
`S_all ≈ S_gpu`, so the traces agree, outcome labels included. -/
theorem theorem4_b_13 (hb : Bulk13 P cls ℓ q) (hk : k ≠ .dfs)
    (h : WT13 P Δ (S.des i k₀ d t q ū Q))
    (hfin : FiniteAt P (rootBranch (.user q) ū) []) :
    WBisimilar (CStep P) (CStep P) (some (S.des i .dfs d t q ū Q))
        (some (S.des i k d t q ū Q)) ∧
      TraceEq (CStep P) (CStep P) (some (S.des i .dfs d t q ū Q)) (some (S.des i k d t q ū Q)) := by
  obtain ⟨sig, _, ht⟩ := des_tree hb h
  have hB := theorem4_b_13_core hb.clauses.ok hb.outcomes hk ht (des_collects (d := d) (t := t)
    (Q := Q) hb h) hfin S i (des_good hb.eligible h)
  exact ⟨hB, hB.traceEq⟩

/-- **Theorem 4(c), v0.13.** Let one of `S_all`, `S_tab`, `S_gpu` be well-typed. If the
depth-first search of the query diverges, `S_all ≈ S_Ω`, so
`Tr(S_all) = Tr(S_Ω) ⊆ Tr(S_tab)`, and the same for `S_gpu`. -/
theorem theorem4_c_13 (hb : Bulk13 P cls ℓ q)
    (h : WT13 P Δ (S.des i k₀ d t q ū Q))
    (hinf : ¬ FiniteAt P (rootBranch (.user q) ū) []) :
    WBisimilar (CStep P) (OStep P i) (some (S.des i .dfs d t q ū Q))
        (.omega (S.des i .dfs d t q ū Q)) ∧
      TraceEq (CStep P) (OStep P i) (some (S.des i .dfs d t q ū Q))
        (.omega (S.des i .dfs d t q ū Q)) ∧
      ∀ k w, Tr (OStep P i) (.omega (S.des i .dfs d t q ū Q)) w →
        Tr (CStep P) (some (S.des i k d t q ū Q)) w := by
  obtain ⟨sig, _, ht⟩ := des_tree hb h
  have hG := des_good hb.eligible h
  have hB := theorem4_c_13_core hb.clauses.ok hb.outcomes ht hinf S i hG
  exact ⟨hB, hB.traceEq, fun k w hw =>
    theorem4_c_13_traces_core hb.clauses.ok hb.outcomes ht hinf k S i hG ((hB.traceEq w).2 hw)⟩

/-- **Theorem 4(c), v0.13, the designated task never reaches its continuation**, in a group or
not. If the depth-first search of the query diverges, every execution `w` from `S_all` ends in a
state where the designated task is still at its query (before or in its search), or it contains
the R-KILL step of that task, in a state where its group has a mark. -/
theorem theorem4_c_13_continuation (hb : Bulk13 P cls ℓ q)
    (h : WT13 P Δ (S.des i k₀ d t q ū Q)) (hinf : ¬ FiniteAt P (rootBranch (.user q) ū) [])
    {w : List Label13} {o : Option State13}
    (hx : Run (CStep P) (some (S.des i .dfs d t q ū Q)) w o) :
    (∃ S₁ st, o = some S₁ ∧ S₁.T i = some ⟨.act (.all .dfs d t (.user q) ū) Q, st⟩ ∧
        DesSt P d t q ū Q st) ∨
      ∃ S₁ w₁ w₂, Run (CStep P) (some (S.des i .dfs d t q ū Q)) w₁ (some S₁) ∧
        (∃ st, S₁.T i = some ⟨.act (.all .dfs d t (.user q) ū) Q, st⟩ ∧ DesSt P d t q ū Q st) ∧
        Doomed S₁ i ∧
        Run (CStep P) (some (settle (S₁.killed i (.act (.all .dfs d t (.user q) ū) Q)))) w₂ o ∧
        w = w₁ ++ w₂ := by
  obtain ⟨sig, _, ht⟩ := des_tree hb h
  exact theorem4_c_13_no_continuation hb.clauses.ok hb.outcomes ht hinf S i
    (des_good hb.eligible h) hx

/-- **Theorem 4(c), v0.13, halting.** As `theorem4_c_13`, with the designated task in no group
(`grp i = ⊤`): after every execution from `S_all` it is still at its query and the program
cannot halt; no trace of `S_all` and none of `S_Ω` has an outcome label; and if `S_tab` can halt,
then `S_all ≉ₜᵣ S_tab`. In a group these are false (R42). -/
theorem theorem4_c_13_halting (hb : Bulk13 P cls ℓ q)
    (h : WT13 P Δ (S.des i k₀ d t q ū Q))
    (hinf : ¬ FiniteAt P (rootBranch (.user q) ū) []) (hg : S.grp i = none) :
    (∀ w o, Run (CStep P) (some (S.des i .dfs d t q ū Q)) w o → ∃ S₁, o = some S₁ ∧
        (∃ st, S₁.T i = some ⟨.act (.all .dfs d t (.user q) ū) Q, st⟩ ∧ DesSt P d t q ū Q st) ∧
        ∀ ℓ, ¬ Step13 P S₁ ℓ none) ∧
      (∀ w, Tr (CStep P) (some (S.des i .dfs d t q ū Q)) w → .ok ∉ w ∧ .dead ∉ w) ∧
      (∀ w, Tr (OStep P i) (.omega (S.des i .dfs d t q ū Q)) w → .ok ∉ w ∧ .dead ∉ w) ∧
      ∀ k w, Tr (CStep P) (some (S.des i k d t q ū Q)) w → (.ok ∈ w ∨ .dead ∈ w) →
        ¬ TraceEq (CStep P) (CStep P) (some (S.des i .dfs d t q ū Q))
          (some (S.des i k d t q ū Q)) := by
  obtain ⟨sig, _, ht⟩ := des_tree hb h
  have hG := des_good hb.eligible h
  have hB := theorem4_c_13_core hb.clauses.ok hb.outcomes ht hinf S i hG
  have hno : ∀ w, Tr (CStep P) (some (S.des i .dfs d t q ū Q)) w → .ok ∉ w ∧ .dead ∉ w :=
    fun w ⟨_, hx⟩ =>
      (theorem4_c_13_no_outcome hb.clauses.ok hb.outcomes ht hinf S i hG hg hx).2
  exact ⟨fun w o hx => (theorem4_c_13_no_outcome hb.clauses.ok hb.outcomes ht hinf S i hG hg hx).1,
    hno, fun w hw => hno w ((hB.traceEq w).2 hw), fun k w hw hh =>
    theorem4_c_13_strict hb.clauses.ok hb.outcomes ht hinf k S i hG hg hw hh⟩

end Inst

end StreamLog
