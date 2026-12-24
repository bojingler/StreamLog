/-
StreamLog v0.13.12, §4.3: **progress on what the specification states**.

`theorem2_13` has four premises that are not standing hypotheses of §4: variants of the
procedure clauses exist, every finite list of terms has a set value, and so have the answers of
every bulk query. This file proves progress from what stands behind them:

* `ProcVariantsAt`, which `procVariantsAt_of_clauses` proves for the variants of §1.7, and the
  instances of the calls of the state being instances of value types (`State13.ValInst`);
* `Program.OrderOk`, the sentence of §1.2 on the order `≺`, for the set that R-ALL-DONE and
  R-ALL-FAIL compare: what an `all` collects are values of one name-free type (`allSet_exists`);
* `ExtFinite`, the finiteness of `ext(p)(V̄)` (Lemma 7(a)) and nothing else about it, for
  R-TAB-ALL, R-GPU-ALL and their failures: a row of `ext(p)` gives at most one answer, which is
  a value of one name-free type (`bulkSet_exists`).
-/
import StreamLog.ProcVariants
import StreamLog.Order

namespace StreamLog

/-- **Lemma 7(a)**, the finiteness alone: for an eligible predicate `p` and values `V̄` at its
`+` positions, `ext(p)(V̄)` is finite. -/
def ExtFinite (P : Program) : Prop :=
  ∀ (p : Sym) (sig : List (IO × Ty)), P.D.predSig p = some sig → P.D.gpuEligible p →
    ∀ V : List Term, ∃ l : List (List Term), ∀ ā, P.bulkExt p ā →
      pick .inp (sig.map Prod.fst) ā = V → ā ∈ l

theorem Term.subst_no_vars {t : Term} (h : t.vars = []) (θ : Subst) : t.subst θ = t := by
  rw [Term.subst_congr (θ' := Subst.empty) t (fun x hx => by rw [h] at hx; cases hx),
    Term.subst_empty]

section Sets

variable {P : Program} {Δ : NCtx} {Γ : Ctx} {Pi : PCtx}

/-- The `+` arguments of a query are ground: a unifier leaves them alone. -/
theorem QArgs.pick_inp {D : Decls} (hU : Γ.AllU) {sig : List (IO × Ty)} {ū : List Term}
    (ha : QArgs D Δ Γ sig ū) (η : Subst) :
    pick .inp (sig.map Prod.fst) (Term.substL η ū) = pick .inp (sig.map Prod.fst) ū := by
  induction ha with
  | nil => rfl
  | @cons m τ sig u ū _ hg _ ih =>
    cases m with
    | inp =>
      have e : u.subst η = u := Term.subst_no_vars (hU.gr_closed (hg rfl)) η
      simp only [List.map_cons, Term.substL, pick, ite_true, ih, e]
    | out => simpa only [List.map_cons, Term.substL, pick, reduceCtorEq, ite_false] using ih

/-- **R-ALL-DONE, R-ALL-FAIL**: what an exhausted `all` has collected has a set value. -/
theorem allSet_exists (hP : P.Ok) (hord : P.OrderOk) (hU : Γ.AllU) {d t : Term} {p : PredSym}
    {ū : List Term} {Q : Proc}
    (hty : Typed P.D VSet.empty Γ Δ Pi (.act (.all .dfs d t p ū) Q)) {Y : List Subst}
    (htrav : Trav P p ū ([], Y)) {A : List Term}
    (hA : ∀ v, v ∈ A ↔ ∃ η, η ∈ Y ∧ v = t.subst η) : ∃ s, SetOf P (fun v => v ∈ A) s := by
  cases hty with
  | @all _ _ _ _ _ _ _ τ _ _ _ hq ht hg _ hnf _ _ =>
    obtain ⟨sig, hsig, ha, rfl⟩ := hq
    have hinv := Trav.inv' hP (lemma5_a_sig hU hsig ha) htrav
    refine setOf_exists (hord τ) (fun v hv => ?_) ⟨A, fun v hv => hv⟩
    obtain ⟨η, hη, rfl⟩ := (hA v).mp hv
    obtain ⟨r, hmg, hrc, hrt⟩ := hinv.2 η hη
    have hv := template_value (mguTyped P.D) hU ha ht hg hrc hrt hmg
    exact hv.to_empty_world (fun x hx => hv.vars_dom x hx rfl) hnf

/-- **R-TAB-ALL, R-GPU-ALL and their failures**: the answers of a well-typed bulk query have a
set value, when `ext(p)(V̄)` is finite. -/
theorem bulkSet_exists (hP : P.Ok) (hord : P.OrderOk) (hfin : ExtFinite P) (hU : Γ.AllU)
    {kd : AllKind} {d t : Term} {p : PredSym} {ū : List Term} {Q : Proc}
    (hty : Typed P.D VSet.empty Γ Δ Pi (.act (.all kd d t p ū) Q)) (hkd : kd ≠ .dfs) :
    ∀ r : Ref, p = .user r → ∃ s, SetOf P (BulkAns P t r.sym ū) s := by
  classical
  rintro r rfl
  cases hty with
  | @all _ _ _ _ _ _ _ τ _ _ _ hq ht hg _ hnf hgpu _ =>
    obtain ⟨sig, hsig, ha, rfl⟩ := hq
    -- an answer is a value of `τ`, and it is determined by its row
    have hval : ∀ ā η, P.bulkExt r.sym ā → IsMgu η ū ā → HasTy P.D Δ Ctx.empty (t.subst η) τ := by
      intro ā η hā hη
      have hāt : TyL P.D NCtx.empty Ctx.empty ā (sig.map Prod.snd) := hP.bulkTyped r sig ā hsig hā
      exact template_value (mguTyped P.D) hU ha ht hg (fun x hx => hāt.vars_dom x hx rfl)
        (hāt.weaken_names (fun n σ hn => by rw [NCtx.empty_apply] at hn; cases hn)) hη
    have huniq : ∀ ā η η', P.bulkExt r.sym ā → IsMgu η ū ā → IsMgu η' ū ā →
        t.subst η = t.subst η' := by
      intro ā η η' hā hη hη'
      have hc := hval ā η hā hη
      have h₁ : (t.subst η).subst η' = t.subst η' := by
        rw [Term.subst_comp]
        exact Term.subst_congr t (fun x _ => by rw [Subst.app_comp]; exact hη.mg η' hη'.unif x)
      rw [← h₁]
      exact (Term.subst_no_vars (List.eq_nil_iff_forall_not_mem.mpr
        (fun x hx => hc.vars_dom x hx rfl)) η').symm
    refine setOf_exists (hord τ) (Y := BulkAns P t r.sym ū) ?_ ?_
    · rintro v ⟨ā, η, hā, hη, rfl⟩
      have hv := hval ā η hā hη
      exact hv.to_empty_world (fun x hx => hv.vars_dom x hx rfl) hnf
    · obtain ⟨sig₀, hs₀, _, rfl⟩ := hsig
      obtain ⟨l, hl⟩ := hfin r.sym sig₀ hs₀ (hgpu hkd) (pick .inp (sig₀.map Prod.fst) ū)
      refine ⟨l.map fun ā => if h : ∃ v, P.bulkExt r.sym ā ∧ ∃ η, IsMgu η ū ā ∧ v = t.subst η
        then Classical.choose h else .var 0, ?_⟩
      rintro v ⟨ā, η, hā, hη, rfl⟩
      have hgr : ∀ x, x ∉ Term.varsL ā := fun x hx =>
        (hP.bulkTyped r _ ā ⟨sig₀, hs₀, by assumption, rfl⟩ hā).vars_dom x hx rfl
      have hin : pick .inp (sig₀.map Prod.fst) ā = pick .inp (sig₀.map Prod.fst) ū := by
        have e := ha.pick_inp hU η
        rw [hη.unif, Term.substL_of_ground hgr] at e
        simpa [Schema.inst, Function.comp_def] using e
      refine List.mem_map.mpr ⟨ā, hl ā hā hin, ?_⟩
      have h : ∃ v, P.bulkExt r.sym ā ∧ ∃ η, IsMgu η ū ā ∧ v = t.subst η := ⟨_, hā, η, hη, rfl⟩
      simp only [h, dite_true]
      obtain ⟨_, η', hη', e⟩ := Classical.choose_spec h
      rw [e]
      exact huniq ā η' η hā hη' hη

end Sets

section Progress

variable {P : Program} {Δ : NCtx} {S : State13} {Pis : Ident → PCtx}

/-- Progress for a task in status `run` that is not doomed, as `progress_run13`, with the
premises of §1.2, §1.7 and Lemma 7(a) in place of the existence of what the rules need. -/
theorem progress_run13C (hP : P.Ok) (hpv : ProcVariantsAt P) (hord : P.OrderOk)
    (hfin : ExtFinite P)
    (hinh : ExtInhabited P) (h : WTW13U P Δ S Pis) (hap : S.BindersApart) {i : Ident}
    {Q : Proc} (hi : S.T i = some ⟨Q, .run⟩) (hnd : ¬ Doomed S i) {Γ : Ctx} (hU : Γ.AllU)
    (hty : Typed P.D VSet.empty Γ Δ (Pis i) Q) (hval : Q.ValInst) : ∃ ℓ S'', Rule13 P S ℓ i S'' := by
  have hnot : ∀ c, c ∈ Q.bn → ¬ Others13 S i c := by
    rintro c hc ⟨j, tj, hji, hj, hcj⟩
    exact hap i j _ tj (Ne.symm hji) hi hj c hc hcj
  have loc : ∀ {ℓ : Label13} {Φ' : FStore} {M' : Name → Option MBox} {t' : Task},
      LStep13 P S (Others13 S i) ⟨Q, .run⟩ ℓ Φ' M' t' → ∃ ℓ S'', Rule13 P S ℓ i S'' :=
    fun hl => ⟨_, _, Rule13.local hi hnd hl⟩
  cases Q with
  | nil => exact ⟨_, _, Rule13.done hi hnd⟩
  | par Q₁ Q₂ =>
    obtain ⟨j, hj, -⟩ := fresh_ident13 h.finT []
    obtain ⟨k, hk, hkj⟩ := fresh_ident13 h.finT [j]
    exact ⟨_, _, Rule13.par hi hnd hj hk
      (fun e => by subst e; exact hkj (List.mem_singleton_self _))⟩
  | newc c τ κ Q' =>
    cases hty with
    | newc hc _ => exact loc (LStep13.newc (h.unalloc_of_dom hc) (hnot c (by simp [Proc.bn])))
  | newf φ τ Q' =>
    cases hty with
    | newf hφ _ _ =>
      exact loc (LStep13.newf (h.unalloc_of_dom hφ) (hnot φ (by simp [Proc.bn])))
  | newce c cp cm μ κ Q' =>
    cases hty with
    | newce hc hcp hcm d₁ d₂ d₃ _ =>
      exact loc (LStep13.newce (h.unalloc_of_dom hc) (h.unalloc_of_dom hcp)
        (h.unalloc_of_dom hcm) d₁ d₂ d₃ (hnot c (by simp [Proc.bn]))
        (hnot cp (by simp [Proc.bn])) (hnot cm (by simp [Proc.bn])))
  | ex x τ Q' =>
    obtain ⟨x', hx'⟩ := exists_fresh (x :: Q'.vars)
    exact loc (LStep13.ex (x' := x') (fun e => hx' (by simp [e])) (fun e => hx' (by simp [e])))
  | ite p ū Q₁ Q₂ => exact loc (LStep13.query QForm.ite)
  | recvc k x ys Q' => exact progress_recv hP hinh h hi hnd hU hty rfl
  | on k x ys Q₁ Q₂ => exact progress_on hP hinh h hi hnd hU hty
  | act a Q' =>
    cases a with
    | send k u => exact progress_send hP hinh h hi hnd hU hty rfl
    | sendc k u ws => exact progress_send hP hinh h hi hnd hU hty rfl
    | recv k x => exact progress_recv hP hinh h hi hnd hU hty rfl
    | unify t₁ t₂ =>
      by_cases hu : Unifiable [t₁] [t₂]
      · obtain ⟨θ, hθ⟩ := mguExists t₁ t₂ hu
        exact loc (LStep13.unify hθ)
      · exact raise13 hi hnd (Raises13.unifyFail hu)
    | bind w u =>
      have hty' : Typed P.D VSet.empty Γ Δ (Pis i) (.act (.bind w u) Q') := hty
      cases hty' with
      | bind hw _ hgu _ =>
        cases w with
        | pvar y => rw [h.pvar i y] at hw; cases hw
        | fut φ =>
          exact loc (LStep13.bind (h.taskOwn i φ _ hw).1 (hU.gr_closed hgu))
    | wait k x =>
      cases hty with
      | wait hk hgk _ _ _ =>
        obtain ⟨φ, f, rfl, hf⟩ := h.fut_pos hP hU hk hgk
        cases f with
        | unbound => exact loc (LStep13.waitSusp hf)
        | val v => exact loc (LStep13.waitReady hf)
        | err e => exact raise13 hi hnd (Raises13.waitErr hf)
    | call q es =>
      cases hty with
      | call hsig _ _ _ _ =>
        obtain ⟨l, hl⟩ := h.unalloc_of_fresh hP
        obtain ⟨ys, B, hv, hfv, hfn⟩ :=
          hpv q _ hsig (hval q List.mem_cons_self) (Proc.act (.call q es) Q').vars (l ++ Q'.bn)
        exact loc (LStep13.proc hv hfv (fun c hc =>
          ⟨hl c (fun h' => hfn c hc (List.mem_append_left _ h')),
            fun h' => hfn c hc (List.mem_append_right _ h')⟩))
    | spawn q es =>
      obtain ⟨j, hj, -⟩ := fresh_ident13 h.finT []
      exact ⟨_, _, Rule13.spawn hi hnd hj⟩
    | group w q es =>
      have hty' : Typed P.D VSet.empty Γ Δ (Pis i) (.act (.group w q es) Q') := hty
      cases hty' with
      | group _ _ _ _ _ _ hw _ =>
        cases w with
        | pvar y => rw [h.pvar i y] at hw; cases hw
        | fut φ =>
          obtain ⟨j, hj, -⟩ := fresh_ident13 h.finT []
          obtain ⟨g, hg⟩ := fresh_group h.finG
          exact ⟨_, _, Rule13.group hi hnd hj hg⟩
    | once p ū => exact loc (LStep13.query QForm.once)
    | all kd d u p ū =>
      cases kd with
      | dfs => exact loc (LStep13.query QForm.all)
      | tabled =>
        have hset := bulkSet_exists hP hord hfin hU hty (by decide)
        cases hty with
        | all _ _ _ _ _ hgpu _ =>
          have he := hgpu (by decide)
          cases p with
          | builtin b => simp [GpuEligible] at he
          | user r =>
            obtain ⟨s, hs⟩ := hset r rfl
            by_cases hu : Unifiable [d] [s]
            · obtain ⟨θ, hθ⟩ := mguExists d s hu
              exact loc (LStep13.bulkAll (by decide) hs hθ)
            · exact raise13 hi hnd (Raises13.bulkFail (by decide) hs hu)
      | gpu =>
        have hset := bulkSet_exists hP hord hfin hU hty (by decide)
        cases hty with
        | all _ _ _ _ _ hgpu _ =>
          have he := hgpu (by decide)
          cases p with
          | builtin b => simp [GpuEligible] at he
          | user r =>
            obtain ⟨s, hs⟩ := hset r rfl
            by_cases hu : Unifiable [d] [s]
            · obtain ⟨θ, hθ⟩ := mguExists d s hu
              exact loc (LStep13.bulkAll (by decide) hs hθ)
            · exact raise13 hi hnd (Raises13.bulkFail (by decide) hs hu)

/-- Progress for a searching task that is not doomed, as `progress_srch13`. -/
theorem progress_srch13C (hP : P.Ok) (hvar : VariantsExist P) (hord : P.OrderOk)
    {i : Ident} {Q : Proc} {Ξ : Stack} {A : List Term}
    (hi : S.T i = some ⟨Q, .srch Ξ A⟩) (hnd : ¬ Doomed S i) {Γ : Ctx} (hU : Γ.AllU)
    (hty : Typed P.D VSet.empty Γ Δ (Pis i) Q) (hinv : SearchInv P Q Ξ A) :
    ∃ ℓ S'', Rule13 P S ℓ i S'' := by
  have loc : ∀ {ℓ : Label13} {Φ' : FStore} {M' : Name → Option MBox} {t' : Task},
      LStep13 P S (Others13 S i) ⟨Q, .srch Ξ A⟩ ℓ Φ' M' t' → ∃ ℓ S'', Rule13 P S ℓ i S'' :=
    fun hl => ⟨_, _, Rule13.local hi hnd hl⟩
  obtain ⟨p, ū, ot, Y, hq, htrav, hA⟩ := hinv
  have hr : Realized P.D Δ p ū := hq.realized hU hty
  obtain ⟨sig, _, hwm, _⟩ := lemma5_trav hP (mguTyped P.D) hr htrav
  cases Ξ with
  | nil =>
    cases hq with
    | once => exact raise13 hi hnd Raises13.onceNo
    | ite => exact loc LStep13.ifNo
    | @all d u _ _ Q' =>
      obtain ⟨s, hs⟩ := allSet_exists hP hord hU hty htrav hA
      by_cases hu : Unifiable [d] [s]
      · obtain ⟨θ, hθ⟩ := mguExists d s hu
        exact loc (LStep13.allDone hs hθ)
      · exact raise13 hi hnd (Raises13.allFail hs hu)
  | cons b Ξ' =>
    have hb := hwm b (List.mem_cons_self ..)
    obtain ⟨r, G⟩ := b
    by_cases hG : G = .nil
    · subst hG
      obtain ⟨σ, hσ⟩ := hb.2
      have hground := (lemma5_d_answer hb).1
      have hunif : Unifiable ū r := ⟨σ, by rw [Term.substL_of_ground hground]; exact hσ.symm⟩
      obtain ⟨θ, hθ⟩ := exists_mgu hunif
      cases hq with
      | once => exact loc (LStep13.onceYes hθ)
      | ite => exact loc (LStep13.ifYes hθ)
      | all => exact loc (LStep13.allAns hθ)
    · obtain ⟨Ξ'', hs⟩ := lemma5_b_progress' hvar hP.aggTyped Ξ' hb hG
      exact loc (LStep13.search hq hs)

/-- **Theorem 2 (progress), v0.13**, from `ProcVariantsAt`, `OrderOk` and `ExtFinite`. -/
theorem theorem2_13C (hP : P.Ok) (hvar : VariantsExist P) (hpv : ProcVariantsAt P)
    (hord : P.OrderOk) (hfin : ExtFinite P) (hinh : ExtInhabited P)
    (h : WTW13U P Δ S Pis) (hval : S.ValInst) (hap : S.BindersApart) {i : Ident} {t : Task}
    (hi : S.T i = some t) (hst : t.st = .run ∨ ∃ Ξ A, t.st = .srch Ξ A) :
    ∃ ℓ S', TStep13 P S ℓ i S' ∧ ℓ ≠ .ok ∧ ℓ ≠ .dead := by
  suffices hr : ∃ ℓ S'', Rule13 P S ℓ i S'' by
    obtain ⟨ℓ, S'', hr⟩ := hr
    exact ⟨ℓ, settle S'', ⟨S'', hr, rfl⟩, hr.prog_label⟩
  obtain ⟨Q, s⟩ := t
  by_cases hd : Doomed S i
  · exact ⟨_, _, Rule13.kill hi hst hd⟩
  obtain ⟨⟨Γ, hU, hty⟩, _, hinv⟩ := h.tasks i _ hi
  rcases hst with hrun | ⟨Ξ, A, hsrch⟩
  · simp only at hrun
    subst hrun
    exact progress_run13C hP hpv hord hfin hinh h hap hi hd hU hty (hval i _ hi)
  · simp only at hsrch
    subst hsrch
    exact progress_srch13C hP hvar hord hi hd hU hty (hinv Ξ A rfl)

end Progress

end StreamLog
