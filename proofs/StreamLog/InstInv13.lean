/-
StreamLog v0.13.12, §3.4, §3.6 and §1.9: **the model of an eligible predicate does not depend on
the instance at which it is called**.

An eligible predicate has no type parameters (§3.6), so its signature is the same at every
instance. A call that a task makes still records an instance substitution, namely the one of the
clause that contains the call (`Ref`), and the model is indexed by it, while `ext(p)` is defined
once (`Program.ExtOf`, at the identity instance). This file proves that the two agree.

* `Derives.reads`: a derivation reads its interpretation at the reachable predicates only.
* `Derives.change_inst`: with every witness allowed, a derivation at one instance is one at any
  other, when the interpretation of the negated calls and aggregates does not depend on the
  instance either.
* `PerfectModel.inst_inv`: for a predicate reachable from one whose reachable signatures are
  closed (`FlatFor.sig`), and inputs of the types of its signature, the perfect model holds the
  same atoms at every instance. The witnesses are restored by `atom_world`: the modes give each
  of them a value of its type, whatever instance the binder is read at.

`ModelAt.inst_inv` (`Theorem4b.lean`) has the same for clauses without negated calls and
aggregates whose binders have closed types; neither is asked here.
-/
import StreamLog.Standing13

namespace StreamLog

section InstInv

variable {P : Program} {cls : Sym → List (List Var × Goal)}

/-- Interpretations that agree on the atoms of `q` agree there whatever kind of symbol it is. -/
theorem Program.atomIn_congr {M M' : Interp} {Ok : Sym → Prop}
    (hM : ∀ r : Ref, Ok r.sym → ∀ vs, M r vs ↔ M' r vs) {q : PredSym}
    (hq : ∀ r, q = .user r → Ok r.sym) (vs : List Term) :
    P.AtomIn M q vs ↔ P.AtomIn M' q vs := by
  cases q with
  | builtin => exact Iff.rfl
  | user r => exact hM r (hq r rfl) vs

/-- The set of an aggregate depends on the atoms of its predicate only. -/
theorem Program.collectsIn_congr_sym {M : Interp} {q q' : PredSym}
    (h : ∀ vs, P.AtomIn M q vs ↔ P.AtomIn M q' vs) (a : List Term) (n : Nat) :
    P.collectsIn M q a n = P.collectsIn M q' a n := by
  have hf : P.TupleIn M q a n = P.TupleIn M q' a n :=
    funext fun w => propext (and_congr_right fun _ => h _)
  unfold Program.collectsIn
  rw [hf]

/-- **A derivation reads its interpretation at the predicates its goal reaches only.** -/
theorem Derives.reads {W : Ty → Term → Prop} {Ok : Sym → Prop}
    (hcl : ∀ q, Ok q → ∀ c, c ∈ cls q → ∀ q', c.2.Calls q' → Ok q') {M M' : Interp}
    (hM : ∀ r : Ref, Ok r.sym → ∀ vs, M r vs ↔ M' r vs) {σ : Subst} {G : Goal}
    (h : Derives (P.withModel M) cls W σ G) : (∀ q, G.Calls q → Ok q) →
    Derives (P.withModel M') cls W σ G := by
  induction h with
  | nil => intro _; exact .nil
  | unify he _ ih => intro hG; exact .unify he (ih hG)
  | ex v hv _ ih => intro hG; exact .ex v hv (ih hG)
  | builtin hb hc _ ih => intro hG; exact .builtin hb hc (ih hG)
  | call σ' hc hlen hpar _ _ ihb ihg =>
    intro hG
    exact .call σ' hc hlen hpar
      (ihb (fun q hq => hcl _ (hG _ (.inl rfl)) _ hc q ((Goal.calls_tsubst _ _ q).1 hq)))
      (ihg (fun q hq => hG q (.inr hq)))
  | @neg σ q ū G hn _ ih =>
    intro hG
    have hq : ∀ r, q = .user r → Ok r.sym := by rintro r rfl; exact hG _ (.inl rfl)
    refine .neg ⟨hn.1, ?_⟩ (ih (fun q' hq' => hG q' (by
      cases q with
      | builtin => exact hq'
      | user => exact .inr hq')))
    show P.negatesIn M' q (Term.substL σ ū) = .exhausted
    rw [← Program.negatesIn_congr (P := P) (Program.atomIn_congr hM hq) (Term.substL σ ū)]
    exact hn.2
  | @agg σ k d zs q ū G ha _ ih =>
    intro hG
    have hq : ∀ r, q = .user r → Ok r.sym := by rintro r rfl; exact hG _ (.inl rfl)
    obtain ⟨hgr, S, hc, hv⟩ := ha
    refine .agg ⟨hgr, S, ?_, hv⟩ (ih (fun q' hq' => hG q' (by
      cases q with
      | builtin => exact hq'
      | user => exact .inr hq')))
    show P.collectsIn M' q _ zs.length = .exhausted S
    rw [← Program.collectsIn_congr (P := P) (Program.atomIn_congr hM hq)]
    exact hc

/-- **With every witness allowed, the instance of a goal does not matter**, when it does not
matter for the interpretation of its negated calls and aggregates. -/
theorem Derives.change_inst {M : Interp}
    (hM : ∀ q s s' vs, M ⟨q, s⟩ vs → M ⟨q, s'⟩ vs) {σ : Subst} {G : Goal}
    (h : Derives (P.withModel M) cls (fun _ _ => True) σ G) :
    ∀ (G₀ : Goal) (s s' : Inst), G = G₀.tsubst s →
      Derives (P.withModel M) cls (fun _ _ => True) σ (G₀.tsubst s') := by
  have hat : ∀ (q : PredSym) (s s' : Inst) (vs : List Term),
      P.AtomIn M (q.tsubst s) vs ↔ P.AtomIn M (q.tsubst s') vs := by
    intro q s s' vs
    cases q with
    | builtin => exact Iff.rfl
    | user r => exact ⟨hM _ _ _ _, hM _ _ _ _⟩
  induction h with
  | nil =>
    intro G₀ s s' e
    cases G₀ <;> simp [Goal.tsubst] at e
    exact .nil
  | unify he _ ih =>
    intro G₀ s s' e
    cases G₀ <;> simp only [Goal.tsubst, reduceCtorEq, Goal.unify.injEq] at e
    obtain ⟨rfl, rfl, e⟩ := e
    exact .unify he (ih _ _ _ e)
  | ex v _ _ ih =>
    intro G₀ s s' e
    cases G₀ <;> simp only [Goal.tsubst, reduceCtorEq, Goal.ex.injEq] at e
    obtain ⟨rfl, _, e⟩ := e
    exact .ex v trivial (ih _ _ _ e)
  | builtin hb hc _ ih =>
    intro G₀ s s' e
    cases G₀ <;> simp only [Goal.tsubst, reduceCtorEq, Goal.call.injEq] at e
    rename_i p _ _
    obtain ⟨hp, rfl, e⟩ := e
    cases p with
    | user => simp [PredSym.tsubst] at hp
    | builtin b' =>
      simp only [PredSym.tsubst, PredSym.builtin.injEq] at hp
      subst hp
      exact .builtin hb hc (ih _ _ _ e)
  | call σ' hc hlen hpar _ _ ihb ihg =>
    intro G₀ s s' e
    cases G₀ <;> simp only [Goal.tsubst, reduceCtorEq, Goal.call.injEq] at e
    rename_i p _ _
    obtain ⟨hp, rfl, e⟩ := e
    cases p with
    | builtin => simp [PredSym.tsubst] at hp
    | user r =>
      simp only [PredSym.tsubst, PredSym.user.injEq] at hp
      subst hp
      exact .call σ' hc hlen hpar (ihb _ _ _ rfl) (ihg _ _ _ e)
  | neg hn _ ih =>
    intro G₀ s s' e
    cases G₀ <;> simp only [Goal.tsubst, reduceCtorEq, Goal.neg.injEq] at e
    obtain ⟨rfl, rfl, e⟩ := e
    refine .neg ⟨hn.1, ?_⟩ (ih _ _ _ e)
    exact Program.negatesIn_exhausted.2 (fun h =>
      Program.negatesIn_exhausted.1 hn.2 ((hat _ s' s _).1 h))
  | agg ha _ ih =>
    intro G₀ s s' e
    cases G₀ <;> simp only [Goal.tsubst, reduceCtorEq, Goal.agg.injEq] at e
    obtain ⟨rfl, rfl, rfl, rfl, rfl, e⟩ := e
    refine .agg ?_ (ih _ _ _ e)
    obtain ⟨hgr, S, hc, hv⟩ := ha
    have hf : ∀ (s : Inst) (zs : List (Var × Ty)),
        (zs.map fun z => (z.1, z.2.isubst s)).map Prod.fst = zs.map Prod.fst := by
      intro s zs; simp
    refine ⟨?_, S, ?_, hv⟩
    · rw [hf]; rw [hf] at hgr; exact hgr
    · rw [hf, List.length_map]
      rw [hf, List.length_map] at hc
      exact (Program.collectsIn_congr_sym (hat _ s' s) _ _).trans hc

/-- **The perfect model of a predicate without type parameters is the same at every instance**,
at inputs of the types of its signature. `root` is a predicate whose reachable predicates have
closed signatures, as an eligible one has (§3.6). -/
theorem PerfectModel.inst_inv (hok : P.ClausesOk cls) (hD : P.D.DataWF) (hB : BuiltinsOk P)
    (hAV : P.AggValues) {ℓ : Sym → Nat} (hs : Stratified cls ℓ) {root : Sym}
    (hcl : ∀ q, PReach cls root q → ∃ sig, P.D.predSig q = some sig ∧ ∀ e, e ∈ sig → e.2.Closed)
    {Δ : NCtx} :
    ∀ L q, PReach cls root q → ℓ q < L → ∀ s s' sig vs, InstSubst P.D s → InstSubst P.D s' →
      P.D.predSig q = some sig → vs.length = sig.length → InpVW P.D Δ sig vs →
      PerfectModel P cls Δ ℓ ⟨q, s⟩ vs → PerfectModel P cls Δ ℓ ⟨q, s'⟩ vs := by
  intro L
  induction L with
  | zero => intro q _ h; exact absurd h (Nat.not_lt_zero _)
  | succ L ih =>
    intro q hq hqL s s' sig vs hsi hsi' hsig hl hin h
    -- the signature of a reachable predicate is the same at every instance
    have hsg : ∀ (r : Ref) sig', PReach cls root r.sym → HasPredSig P.D (.user r) sig' →
        P.D.predSig r.sym = some sig' ∧ InstSubst P.D r.inst := by
      rintro r sig' hr ⟨sig₀, h₀, hi, rfl⟩
      obtain ⟨sig₁, h₁, hc⟩ := hcl _ hr
      rw [h₀] at h₁
      cases h₁
      rw [Schema.inst_of_closed hc]
      exact ⟨h₀, hi⟩
    have hps : ∀ s, InstSubst P.D s → HasPredSig P.D (.user ⟨q, s⟩) sig := by
      intro s hi
      obtain ⟨sig₁, h₁, hc⟩ := hcl _ hq
      rw [hsig] at h₁
      cases h₁
      exact ⟨sig, hsig, hi, (Schema.inst_of_closed hc s).symm⟩
    -- what the clauses of `q` read of the model, at the instance of the call and at one instance
    let N : Interp := fun r vs => (PReach cls root r.sym ∧ ℓ r.sym < ℓ q) ∧
      PerfectModel P cls Δ ℓ r vs
    let N₀ : Interp := fun r vs => (PReach cls root r.sym ∧ ℓ r.sym < ℓ q) ∧
      PerfectModel P cls Δ ℓ ⟨r.sym, Inst.id⟩ vs
    have hNN : ∀ q' vs' sig', HasPredSig P.D q' sig' → vs'.length = sig'.length →
        InpVW P.D Δ sig' vs' → (P.AtomIn N q' vs' ↔ P.AtomIn N₀ q' vs') := by
      intro q' vs' sig' hps' hl' hin'
      cases q' with
      | builtin => exact Iff.rfl
      | user r =>
        show (_ ∧ _) ↔ (_ ∧ _)
        refine and_congr_right fun ⟨hr, hlt⟩ => ?_
        obtain ⟨h₀, hi⟩ := hsg r sig' hr hps'
        exact ⟨ih _ hr (by omega) _ _ _ _ hi instSubst_id h₀ hl' hin',
          ih _ hr (by omega) _ _ _ _ instSubst_id hi h₀ hl' hin'⟩
    have hT : ∀ q' vs' sig', HasPredSig P.D q' sig' → vs'.length = sig'.length →
        InpVW P.D Δ sig' vs' → P.AtomIn N q' vs' → AllVW P.D Δ sig' vs' := by
      intro q' vs' sig' hps' hl' hin' h
      cases q' with
      | builtin => exact builtin_allVW hB hps' hl' hin' h
      | user r =>
        exact (world_levels hok hD hB hAV hs (Δ := Δ) (Δ' := Δ) (fun _ _ h => h) _ r sig' vs'
          (Nat.lt_succ_self _) hps' hl' hin').2 h.2
    have hT₀ : ∀ q' vs' sig', HasPredSig P.D q' sig' → vs'.length = sig'.length →
        InpVW P.D Δ sig' vs' → P.AtomIn N₀ q' vs' → AllVW P.D Δ sig' vs' :=
      fun q' vs' sig' a b c d => hT q' vs' sig' a b c ((hNN q' vs' sig' a b c).2 d)
    -- a call of `q` reads the model at the reachable predicates of the levels below
    have hlev : ∀ s, PerfectModel P cls Δ ℓ ⟨q, s⟩ vs ↔
        ModelAt (P.withModel N) cls Δ ⟨q, s⟩ vs := by
      intro s
      have hcalls : ∀ q', (Goal.call (.user ⟨q, s⟩) vs .nil).Calls q' → PReach cls root q' := by
        rintro q' (rfl | h)
        · exact hq
        · exact h.elim
      have hstep : ∀ q', PReach cls root q' → ∀ c, c ∈ cls q' → ∀ q'', c.2.Calls q'' →
          PReach cls root q'' := fun _ h _ hc _ hq => .step h hc hq
      rw [PerfectModel.fixpoint hs ⟨q, s⟩ vs]
      rw [ModelAt.level (M' := fun r vs => ℓ r.sym < ℓ q ∧ PerfectModel P cls Δ ℓ r vs) hs
        (fun r' hr' ws => ⟨fun h => ⟨hr', h⟩, fun h => h.2⟩)]
      exact ⟨fun h => Derives.reads hstep (fun r hr ws => ⟨fun h => ⟨⟨hr, h.1⟩, h.2⟩,
          fun h => ⟨h.1.2, h.2⟩⟩) h hcalls,
        fun h => Derives.reads hstep (fun r hr ws => ⟨fun h => ⟨h.1.2, h.2⟩,
          fun h => ⟨⟨hr, h.1⟩, h.2⟩⟩) h hcalls⟩
    have h₁ := (atom_world hok hD hB hAV (W₂ := fun _ _ => True) (fun _ _ _ _ => trivial) hNN hT₀
      (hps s hsi) hin ((hlev s).1 h)).1
    -- the instances recorded at the calls of a body are those of the clause under `s`
    have h₂ : Derives (P.withModel N₀) cls (fun _ _ => True) Subst.empty
        (.call (.user ⟨q, s'⟩) vs .nil) := by
      cases h₁ with
      | call σ' hc hlen hpar hb _ =>
        exact .call σ' hc hlen hpar
          (Derives.change_inst (fun _ _ _ _ h => h) hb _ s s' rfl) .nil
    exact (hlev s').2 (atom_world hok hD hB hAV (W₂ := WVal P Δ) (fun _ _ _ h => h)
      (fun q' vs' sig' a b c => (hNN q' vs' sig' a b c).symm) hT (hps s' hsi') hin h₂).1

end InstInv

end StreamLog
