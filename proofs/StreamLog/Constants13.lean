/-
StreamLog v0.13.12, §3.6 and §4.2: **every element of `ext(p)(V̄)` is a tuple of constants**.

"No term of a flat clause builds a value: the constructors in a row pattern take the elements of a
relation apart, and at a record type a pattern is required, so that the columns of a predicate hold
constants only" (§3.6). The types of the columns do not say it: an output position may have a type
such as `option(int)`, whose values are not all constants. The proof follows the modes of a flat
clause (`Flat36`), by induction on the derivation and on the levels:

* an equation relates simple terms, so the side that is ground gives a constant;
* a call gives the outputs of a clause of the callee, by induction;
* `member` gives an element of a set over a row type, which is a constant at a base type and at an
  enumeration, and is taken apart into constants by the pattern at a record type;
* a computing built-in has values of base types, and so have `count` and `sum`;
* `min` and `max` give one of the values of the aggregated variable, and that is a constant by the
  first cases, applied to the atom of the aggregate at the level below.

The last case uses the definition of `min(S)` and `max(S)`: they are first components of tuples of
`S` (§3.4: "the `≺`-least first component", "the `≺`-greatest first component"), the field
`aggPicks` of `Program.Standing13`. From its type alone (`Program.AggValues`) the value of `min` at
`data d = a | f(int)` could be `f(1)` for a set of the constant `a` (`RMin` in
`RegressionConst13.lean`).

* `VW.constLike`, `Term.RowPattern.vars_const`: the elements of sets over row types.
* `perfect_const`: the atoms of the perfect model, in every world.
* **`extOf_constants`**: the rows of `ext(p)(V̄)`.
-/
import StreamLog.Standing13

namespace StreamLog

/-- A value of a base type or of an enumeration is a constant. -/
theorem VW.constLike {D : Decls} {Δ : NCtx} {τ : Ty} {v : Term} (h : VW D Δ τ v)
    (hτ : τ.IsBase ∨ τ.IsEnum D) : v.ConstLike := by
  obtain ⟨_, hty⟩ := h
  rcases hτ with ⟨b, rfl⟩ | ⟨δ, targs, rfl, hc⟩
  · cases hty with
    | var h => cases h
    | const => trivial
  · cases hty with
    | var h => cases h
    | const => trivial
    | con h hl _ =>
      obtain ⟨τs, πs, hcon, _, _, _, rfl⟩ := h
      cases hc _ _ hcon
      cases List.eq_nil_of_length_eq_zero (by simpa using hl)
      trivial

/-- A simple term in which `x` occurs is `x`. -/
theorem Term.Simple.eq_var {rel : List Var} {t : Term} {x : Var} (h : t.Simple rel)
    (hx : x ∈ t.vars) : t = .var x := by
  rcases h with ⟨y, rfl, _⟩ | h
  · rw [List.mem_singleton.1 hx]
  · rw [h.vars_nil] at hx; cases hx

/-- **The variables of a row pattern have constants for their values** (§3.6), where the pattern
has the element type of a relation. -/
theorem Term.RowPattern.vars_const {D : Decls} {rel : List Var} {τ : Ty} {t : Term}
    (h : t.RowPattern D rel τ) {Γ : Ctx} (ht : HasTy D NCtx.empty Γ t τ) {Δ : NCtx} {σ : Subst}
    (hσ : ∀ x, x ∈ t.vars → ∀ τ' m, Γ x = some (τ', m) → VW D Δ τ' (σ.app x)) :
    ∀ x, x ∈ t.vars → (σ.app x).ConstLike := by
  intro x hx
  rcases h with ⟨hτ, hs⟩ | ⟨⟨δ, targs, rfl, hrec⟩, hs⟩
  · rw [hs.eq_var hx] at ht
    cases ht with
    | var hΓ => exact (hσ x hx _ _ hΓ).constLike hτ
  · rcases hs with hs | ⟨g, ts, rfl, hs⟩
    · rw [hs.vars_nil] at hx; cases hx
    · obtain ⟨u, hu, hxu⟩ := Term.mem_varsL.1 (show x ∈ Term.varsL ts from hx)
      cases ht with
      | @con _ _ _ τs _ _ hcon hl hargs =>
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hu
        have hi' : i < τs.length := hl ▸ hi
        have hz : (ts[i], τs[i]) ∈ ts.zip τs :=
          List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩
        have hty := hargs _ hz
        rw [(hs _ hu).eq_var hxu] at hty
        cases hty with
        | var hΓ =>
          exact (hσ x hx _ _ hΓ).constLike (hrec g τs hcon _ (List.getElem_mem hi'))

/-! ### Instances of a flat clause -/

theorem Goal.FlatBody.tsubst {D : Decls} {sig : List (IO × Ty)} {ys : List Var} (s : Inst) :
    ∀ {G : Goal}, G.FlatBody D sig ys → (G.tsubst s).FlatBody D sig ys
  | .nil, _ => trivial
  | .unify _ _ G, h => ⟨h.1, h.2.1, Goal.FlatBody.tsubst s (G := G) h.2.2⟩
  | .ex _ _ G, h => Goal.FlatBody.tsubst s (G := G) h
  | .call (.user _) _ G, h => ⟨h.1, Goal.FlatBody.tsubst s (G := G) h.2⟩
  | .call (.builtin _) _ G, h => ⟨h.1, Goal.FlatBody.tsubst s (G := G) h.2⟩
  | .neg (.user _) _ G, h => ⟨h.1, Goal.FlatBody.tsubst s (G := G) h.2⟩
  | .neg (.builtin _) _ G, h => ⟨h.1, Goal.FlatBody.tsubst s (G := G) h.2⟩
  | .agg _ _ _ (.user _) _ G, h => ⟨h.1, h.2.1, Goal.FlatBody.tsubst s (G := G) h.2.2⟩
  | .agg _ _ _ (.builtin _) _ G, h => ⟨h.1, h.2.1, Goal.FlatBody.tsubst s (G := G) h.2.2⟩

/-- A relation parameter is ground in the context of the clause head, at its type. -/
theorem relParam_ctx : ∀ {sig : List (IO × Ty)} {ys : List Var} {s : Var} {τ : Ty}, ys.Nodup →
    RelParam sig ys s τ → qparamCtx sig ys s = some (.set τ, .g)
  | [], _, _, _, _, h => by simp [RelParam] at h
  | _ :: _, [], _, _, _, h => by simp [RelParam] at h
  | (m, τ') :: sig, y :: ys, s, τ, hnd, h => by
    have hnd' := List.nodup_cons.1 hnd
    simp only [RelParam, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨⟨rfl, rfl⟩, rfl⟩ | h
    · simp [qparamCtx, Ctx.ext]
    · have hne : s ≠ y := fun e => hnd'.1 (e ▸ (List.of_mem_zip h).2)
      simpa [qparamCtx, Ctx.ext, hne] using relParam_ctx hnd'.2 h

/-- The signature at which `member(t, s)` is typed. -/
theorem member_typed {D : Decls} {Γ : Ctx} {sig : List (IO × Ty)} {t : Term} {s : Var} {τ : Ty}
    (hb : D.builtinSig "member" = some memberSchema) (hps : HasPredSig D .member sig)
    (hqa : QArgs D NCtx.empty Γ sig [t, .var s]) {m : Mode} (hΓ : Γ s = some (.set τ, m)) :
    HasTy D NCtx.empty Γ t τ ∧ qOuts sig [t, .var s] = [t] := by
  obtain ⟨sch, hsch, σ, _, rfl⟩ := hps
  have hsch' : D.builtinSig "member" = some sch := hsch
  rw [hb] at hsch'
  cases hsch'
  cases hqa with
  | cons ht _ hqa =>
    cases hqa with
    | cons hs _ _ =>
      refine ⟨?_, rfl⟩
      have e : (Ty.set (nfParam 0)).isubst σ = .set τ := by
        cases hs with
        | var h => rw [hΓ] at h; cases h; rfl
      simp only [Ty.isubst, Ty.set.injEq] at e
      simpa [Ty.isubst, e] using ht

theorem Ctx.isG_of_mark {Γ : Ctx} {xs : List Var} {x : Var} (hx : x ∉ xs)
    (h : (Γ.mark xs).isG x = true) : Γ.isG x = true := by
  obtain ⟨τ, h⟩ := Ctx.isG_iff.mp h
  obtain ⟨m₀, h₀, e⟩ := Ctx.mark_eq_some.mp h
  simp only [hx, ite_false] at e
  subst e
  exact Ctx.isG_iff.mpr ⟨τ, h₀⟩

section Constants

variable {P : Program} {cls : Sym → List (List Var × Goal)} {ℓ ρ : Sym → Nat} {root : Sym}
  {Δ : NCtx}

/-- The variables at the outputs of a flat call are at output positions of the atom's values. -/
theorem FlatCall.out_val {D : Decls} {rel : List Var} {r : Ref} {ū : List Term}
    {sig : List (IO × Ty)} (h : D.FlatCall rel r ū) (hsig : D.predSig r.sym = some sig) {x : Var}
    (hx : x ∈ Term.varsL (qOuts sig ū)) (σ : Subst) :
    σ.app x ∈ pick .out (sig.map Prod.fst) (Term.substL σ ū) := by
  obtain ⟨sig', hs', _, hout⟩ := h
  rw [hsig] at hs'
  cases hs'
  rw [qOuts_eq_pick] at hx
  obtain ⟨u, hu, hxu⟩ := Term.mem_varsL.1 hx
  have e := (hout u hu).eq_var hxu
  subst e
  rw [Term.substL_eq_map]
  exact mem_pick_map (f := Term.subst σ) hu

theorem QArgs.typed_at {D : Decls} {Δ' : NCtx} {Γ : Ctx} {sig : List (IO × Ty)}
    {ū : List Term} (h : QArgs D Δ' Γ sig ū) :
    ∀ i (hi : i < sig.length) (hi' : i < ū.length), HasTy D Δ' Γ ū[i] (sig[i]).2 := by
  induction h with
  | nil => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | cons hu _ _ ih =>
    intro i hi hi'
    cases i with
    | zero => exact hu
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi')

/-- **The aggregated variable has constants for its values**: the first component of a tuple at
which the atom of a flat aggregate holds. -/
theorem aggregated_const (hB : BuiltinsOk P) (F : Flat36 P.D cls ρ root) {M : Interp} {L : Nat}
    (hM : ∀ (r : Ref) sig vs, PReach cls root r.sym → ℓ r.sym < L →
      HasPredSig P.D (.user r) sig → vs.length = sig.length → InpVW P.D Δ sig vs → M r vs →
      ∀ v, v ∈ pick .out (sig.map Prod.fst) vs → v.ConstLike)
    {sig sig' : List (IO × Ty)} {ys : List Var} {Γ : Ctx} {σ : Subst} {q : PredSym}
    {ū : List Term} {z₁ : Var × Ty} {zs' : List (Var × Ty)} {w₀ : Term} {ws : List Term}
    (hbel : q.Below ℓ L) (hreach : ∀ r, q = .user r → PReach cls root r.sym)
    (hf : P.D.FlatSource sig ys q ū) (hfr : ∀ z, z ∈ z₁ :: zs' → Γ z.1 = none)
    (hnd : ((z₁ :: zs').map Prod.fst).Nodup) (hps : HasPredSig P.D q sig')
    (hqa : QArgs P.D NCtx.empty (Γ.extL (z₁ :: zs')) sig' ū)
    (hgv : ∀ x, x ∈ Term.varsL ū → x ∉ (z₁ :: zs').map Prod.fst → (σ.app x).vars = [])
    (htg : ((Γ.extL (z₁ :: zs')).mark (Term.varsL (qOuts sig' ū))).isG z₁.1 = true)
    (hT : ∀ x τ m, Γ x = some (τ, m) → VW P.D Δ τ (σ.app x))
    (hR : ∀ s τ, RelParam sig ys s τ → Γ s = some (.set τ, .g))
    (hl : (w₀ :: ws).length = (z₁ :: zs').length)
    (hm : P.AtomIn M q (aggInst (canonAtom ((z₁ :: zs').map Prod.fst)
      (Term.substL (σ.eraseL ((z₁ :: zs').map Prod.fst)) ū)) (w₀ :: ws))) :
    w₀.ConstLike := by
  generalize hzs : z₁ :: zs' = zs at *
  have hz : z₁ ∈ zs := hzs ▸ List.mem_cons_self
  have hlxs : (zs.map Prod.fst).length = zs.length := List.length_map _
  -- the atom under the group, with the tuple variables left
  have hvx : ∀ x, x ∈ Term.varsL (Term.substL (σ.eraseL (zs.map Prod.fst)) ū) →
      x ∈ zs.map Prod.fst := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := (Term.mem_varsL_substL ū).1 hx
    by_cases hyz : y ∈ zs.map Prod.fst
    · have e : (σ.eraseL (zs.map Prod.fst)).app y = .var y := by
        simp [Subst.app, Subst.eraseL_mem hyz]
      rw [e] at hxy
      simp only [Term.vars, List.mem_singleton] at hxy
      rw [hxy]; exact hyz
    · have e : (σ.eraseL (zs.map Prod.fst)).app y = σ.app y := by
        simp [Subst.app, Subst.eraseL_not_mem hyz]
      rw [e, hgv y hy hyz] at hxy
      cases hxy
  let θ : Subst := (σ.eraseL (zs.map Prod.fst)).comp (Subst.zip (zs.map Prod.fst) (w₀ :: ws))
  rw [aggInst_canon hnd (by rw [hl, hlxs]) hvx, Term.substL_comp] at hm
  have hθ : GInvW P.D Δ (Γ.extL zs) θ := by
    intro x τ hx
    have hxz : x ∉ zs.map Prod.fst := by
      intro hxz
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hxz
      rw [Ctx.extL_mem Γ zs hnd hz] at hx
      simp at hx
    rw [Ctx.extL_not_mem Γ zs hxz] at hx
    have hvw := hT x τ _ hx
    have e : θ.app x = σ.app x := by
      show ((σ.eraseL (zs.map Prod.fst)).comp (Subst.zip (zs.map Prod.fst) (w₀ :: ws))).app x = _
      rw [Subst.app_comp]
      have e₁ : (σ.eraseL (zs.map Prod.fst)).app x = σ.app x := by
        simp [Subst.app, Subst.eraseL_not_mem hxz]
      rw [e₁]
      exact Term.subst_eq_self (fun z hz => absurd hz (hvw.1 z))
    rw [e]
    exact hvw
  have hlen : sig'.length = ū.length := hqa.length_eq
  have hin := hqa.inp_vw hθ
  have hmem : z₁.1 ∈ Term.varsL (qOuts sig' ū) :=
    Ctx.mem_of_isG_mark (Ctx.extL_mem Γ zs hnd hz) htg
  have e₀ : θ.app z₁.1 = w₀ := by
    show ((σ.eraseL (zs.map Prod.fst)).comp (Subst.zip (zs.map Prod.fst) (w₀ :: ws))).app z₁.1 = _
    rw [Subst.app_comp]
    have e₁ : (σ.eraseL (zs.map Prod.fst)).app z₁.1 = .var z₁.1 := by
      simp [Subst.app, Subst.eraseL_mem (List.mem_map_of_mem hz)]
    rw [e₁, ← hzs]
    simp [Term.subst, Subst.zip, Subst.app, Subst.upd]
  rw [← e₀]
  cases q with
  | user r =>
    obtain ⟨sig₀, hsig₀, hi, rfl⟩ := hps
    obtain ⟨sig₁, hsig₁, hF⟩ := F.sig _ (hreach r rfl)
    have hsig₀' : P.D.predSig r.sym = some sig₀ := hsig₀
    rw [hsig₀'] at hsig₁
    cases hsig₁
    have hcl := Schema.inst_of_closed (fun e he => (hF e he).1) r.inst
    rw [hcl] at hmem hlen hin
    exact hM r sig₀ _ (hreach r rfl) hbel ⟨sig₀, hsig₀, hi, hcl.symm⟩
      (by rw [Term.length_substL]; exact hlen.symm) hin hm _ (FlatCall.out_val hf hsig₀' hmem θ)
  | builtin b =>
    obtain ⟨rfl, hs', t, s, τ, rfl, hrp, hpat⟩ := hf
    have hΓs := hR s τ hrp
    have hsz : s ∉ zs.map Prod.fst := by
      intro h
      obtain ⟨z, hz', e⟩ := List.mem_map.1 h
      have := hfr z hz'
      rw [e, hΓs] at this
      cases this
    obtain ⟨hty, ho⟩ := member_typed hs' hps hqa (by rw [Ctx.extL_not_mem Γ zs hsz]; exact hΓs)
    have hall := builtin_allVW hB hps (by rw [Term.length_substL]; exact hlen.symm) hin hm
    have hout := hqa.out_inv (allVW_pick .out (by rw [Term.length_substL]; exact hlen) hall)
    rw [ho] at hmem hout
    have hv : ∀ x, x ∈ Term.varsL [t] ↔ x ∈ t.vars := fun x => by simp [Term.varsL]
    exact hpat.vars_const hty (fun x hx τ' m hΓ => hout x ((hv x).2 hx) τ' m hΓ) _
      ((hv _).1 hmem)

/-- **A derivation of a flat goal gives every variable that is not a relation parameter a
constant**, if the atoms of the levels below have constants in their output columns. -/
theorem derives_const (hok : P.ClausesOk cls) (hD : P.D.DataWF) (hB : BuiltinsOk P)
    (hpk : P.AggPicks) (F : Flat36 P.D cls ρ root) (hs : Stratified cls ℓ) {M : Interp} {L : Nat}
    (hM : ∀ (r : Ref) sig vs, PReach cls root r.sym → ℓ r.sym < L →
      HasPredSig P.D (.user r) sig → vs.length = sig.length → InpVW P.D Δ sig vs → M r vs →
      ∀ v, v ∈ pick .out (sig.map Prod.fst) vs → v.ConstLike) :
    ∀ {σ : Subst} {G : Goal}, Derives (P.withModel M) cls (WVal P Δ) σ G →
      ∀ {sig : List (IO × Ty)} {ys : List Var} {O : VSet} {Γ : Ctx}, G.Strat ℓ L →
        (∀ q, G.Calls q → PReach cls root q) → G.FlatBody P.D sig ys →
        PTyped P.D NCtx.empty O Γ G →
        (∀ x τ m, Γ x = some (τ, m) → VW P.D Δ τ (σ.app x)) →
        (∀ s τ, RelParam sig ys s τ → Γ s = some (.set τ, .g)) →
        (∀ x, Γ.isG x = true → x ∉ relParams sig ys → (σ.app x).ConstLike) →
        (∀ x, O x → Γ x ≠ none) →
        ∀ x, O x → x ∉ relParams sig ys → (σ.app x).ConstLike := by
  intro σ G h
  induction h with
  | nil =>
    intro sig ys O Γ _ _ _ ht _ _ hC _ x hx hxr
    cases ht with
    | nil hO => exact hC x (hO x hx) hxr
  | @unify σ t₁ t₂ G heq _ ih =>
    intro sig ys O Γ hst hcl hf ht hT hR hC hO
    cases ht with
    | unify _ _ ht' =>
      have back : ∀ x τ m, (Γ.markEq t₁ t₂) x = some (τ, m) → ∃ m₀, Γ x = some (τ, m₀) := by
        intro x τ m hx
        unfold Ctx.markEq at hx
        split at hx
        · obtain ⟨m₀, hm₀, _⟩ := Ctx.mark_eq_some.mp hx
          exact ⟨m₀, hm₀⟩
        · exact ⟨m, hx⟩
      refine ih (Γ := Γ.markEq t₁ t₂) hst hcl hf.2.2 ht' (fun x τ m hx => ?_) (fun s τ hs => ?_)
        (fun x hx hxr => ?_) (fun x hx e => ?_)
      · obtain ⟨m₀, h₀⟩ := back x τ m hx
        exact hT x τ m₀ h₀
      · have h₀ := hR s τ hs
        unfold Ctx.markEq
        split
        · exact Ctx.mark_eq_some.mpr ⟨.g, h₀, by simp⟩
        · exact h₀
      · -- the side that is ground has a constant for its value, and so has the other
        have key : ∀ t : Term, t.Simple (relParams sig ys) → Γ.gr t → (t.subst σ).ConstLike := by
          rintro t (⟨y, rfl, hy⟩ | hc) hg
          · exact hC y (hg y (List.mem_singleton_self y)) hy
          · rw [hc.subst σ]; exact hc
        unfold Ctx.markEq at hx
        by_cases hgr : (Γ.grB t₁ || Γ.grB t₂) = true
        · simp only [hgr, ite_true] at hx
          by_cases hin : x ∈ t₁.vars ++ t₂.vars
          · have h₁ : (t₁.subst σ).ConstLike := by
              rcases Bool.or_eq_true_iff.mp hgr with hg | hg
              · exact key t₁ hf.1 (Ctx.grB_iff.mp hg)
              · rw [heq]; exact key t₂ hf.2.1 (Ctx.grB_iff.mp hg)
            rcases List.mem_append.1 hin with hin | hin
            · rw [hf.1.eq_var hin] at h₁; exact h₁
            · rw [heq, hf.2.1.eq_var hin] at h₁; exact h₁
          · exact hC x (Ctx.isG_of_mark hin hx) hxr
        · simp only [hgr, Bool.false_eq_true, ite_false] at hx
          exact hC x hx hxr
      · obtain ⟨⟨τ, m⟩, h₀⟩ := Option.ne_none_iff_exists'.mp (hO x hx)
        obtain ⟨m', h'⟩ := Ctx.markEq_some (t₁ := t₁) (t₂ := t₂) h₀
        rw [e] at h'
        cases h'
  | @ex σ x τ G v hv _ ih =>
    intro sig ys O Γ hst hcl hf ht hT hR hC hO y hy hyr
    cases ht with
    | ex hx ht' =>
      have hyx : y ≠ x := fun e => hO y hy (e ▸ hx)
      have := ih (Γ := Γ.ext x τ .u) hst hcl hf ht' (fun z τ' m hz => by
          by_cases e : z = x
          · subst e
            simp only [Ctx.ext, ite_true, Option.some.injEq, Prod.mk.injEq] at hz
            obtain ⟨rfl, _⟩ := hz
            rw [Subst.app_upd_self]; exact hv
          · rw [Subst.app_upd_ne _ e]
            exact hT z τ' m (by simpa [Ctx.ext, e] using hz))
        (fun s τ' hs => by
          have h₀ := hR s τ' hs
          have e : s ≠ x := fun e => by rw [e, hx] at h₀; cases h₀
          simpa [Ctx.ext, e] using h₀)
        (fun z hz hzr => by
          by_cases e : z = x
          · subst e; simp [Ctx.isG, Ctx.ext] at hz
          · rw [Subst.app_upd_ne _ e]
            exact hC z (by simpa [Ctx.isG, Ctx.ext, e] using hz) hzr)
        (fun z hz => by
          by_cases e : z = x
          · simp [Ctx.ext, e]
          · rcases hz with hz | hz
            · simpa [Ctx.ext, e] using hO z hz
            · exact absurd hz e) y (.inl hy) hyr
      rwa [Subst.app_upd_ne _ hyx] at this
  | @builtin σ b ū G sch hb hc _ ih =>
    intro sig ys O Γ hst hcl hf ht hT hR hC hO
    cases ht with
    | call hq ht' =>
      obtain ⟨sig', hps, hqa, rfl⟩ := hq
      refine ih hst hcl hf.2 ht' (fun x τ m hx => ?_) (fun s τ hs => ?_) (fun x hx hxr => ?_)
        (fun x hx e => hO x hx (Ctx.mark_eq_none.mp e))
      · obtain ⟨m₀, h₀, _⟩ := Ctx.mark_eq_some.mp hx
        exact hT x τ m₀ h₀
      · exact Ctx.mark_eq_some.mpr ⟨.g, hR s τ hs, by simp⟩
      · by_cases hxo : x ∈ Term.varsL (qOuts sig' ū)
        · rcases hf.1 with ⟨⟨sch', hs', hinp⟩, _⟩ | ⟨rfl, hs', t, s, τ, rfl, hrp, hpat⟩ | hcomp
          · -- a test has no outputs
            obtain ⟨sch₂, hs₂, θ, _, rfl⟩ := hps
            have hs₂' : P.D.builtinSig b = some sch₂ := hs₂
            rw [hs'] at hs₂'
            cases hs₂'
            rw [qOuts_eq_pick, pick_eq_nil ū (fun m' hm => by
              obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
              obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
              show e'.1 ≠ _
              rw [hinp e' he']; decide)] at hxo
            cases hxo
          · obtain ⟨hty, ho⟩ := member_typed hs' hps hqa (hR s τ hrp)
            rw [ho] at hxo
            have hxt : x ∈ t.vars := by simpa [Term.varsL] using hxo
            exact hpat.vars_const hty (fun z _ τ' m hz => hT z τ' m hz) x hxt
          · -- a computing built-in has base types only
            obtain ⟨⟨_, sch', hs', _, hbase⟩, hsimple⟩ := hcomp
            obtain ⟨sch₂, hs₂, θ, _, rfl⟩ := hps
            have hs₂' : P.D.builtinSig b = some sch₂ := hs₂
            rw [hs'] at hs₂'
            cases hs₂'
            obtain ⟨u, hu, hxu⟩ := Term.mem_varsL.1 hxo
            have hu' := qOuts_sub _ _ _ hu
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hu'
            have hl := hqa.length_eq
            have hi' : i < (Schema.inst sch' θ).length := by omega
            have hty := hqa.typed_at i hi' hi
            rw [(hsimple _ hu').eq_var hxu] at hty
            have hb' : ((Schema.inst sch' θ)[i]).2.IsBase := by
              have hi₂ : i < sch'.length := by simpa [Schema.inst] using hi'
              obtain ⟨β, hβ⟩ := hbase _ (List.getElem_mem hi₂)
              refine ⟨β, ?_⟩
              simp [Schema.inst, hβ]
            cases hty with
            | var hΓ => exact (hT x _ _ hΓ).constLike (.inl hb')
        · exact hC x (Ctx.isG_of_mark hxo hx) hxr
  | @call σ p ū G c σ' hc hlen₀ hpar _ _ ihb ihg =>
    intro sig ys O Γ hst hcl hf ht hT hR hC hO
    cases ht with
    | call hq ht' =>
      obtain ⟨sig', ⟨sig₀, hsig₀, hinst, rfl⟩, hqa, rfl⟩ := hq
      have hpr : PReach cls root p.sym := hcl _ (.inl rfl)
      obtain ⟨sig₁, hsig₁, hF⟩ := F.sig _ hpr
      have hsig₀' : P.D.predSig p.sym = some sig₀ := hsig₀
      rw [hsig₀'] at hsig₁
      cases hsig₁
      have hcok := PureClauseOk.inst hD hinst (hok.pred p.sym sig₀ hsig₀ c hc)
      rw [Schema.inst_of_closed (fun e he => (hF e he).1)] at hqa ht' hcok
      -- the parameters of the callee have the values of the actuals, which are typed
      have hT' : ∀ y τ m, qparamCtx sig₀ c.1 y = some (τ, m) → VW P.D Δ τ (σ'.app y) := by
        intro y τ m hy
        obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp
          (Subst.zip_ne_none hlen₀ (qparamCtx_mem hy))
        obtain ⟨io, τ', hctx, hty, _, _⟩ := qargs_head hqa hcok.arity hu
        rw [hy] at hctx
        simp only [Option.some.injEq, Prod.mk.injEq] at hctx
        obtain ⟨rfl, _⟩ := hctx
        rw [hpar y (by rw [hu]; simp), Subst.app_of_some hu]
        exact hty.vw_subst (fun x _ τ' m hx => hT x τ' m hx)
      have hbody := ihb (sig := sig₀) (ys := c.1) (((hs _ c hc).mono hst.1).tsubst p.inst)
        (fun q hq => .step hpr hc ((Goal.calls_tsubst p.inst c.2 q).1 hq))
        ((F.forms _ sig₀ hpr hsig₀' c hc).tsubst p.inst) hcok.typed hT'
        (fun s τ hs => relParam_ctx hcok.linear hs)
        (fun x hx hxr => absurd (qparamCtx_isG hx) hxr) (qparamObl_dom _ c.1)
      refine ihg hst.2 (fun q hq => hcl q (.inr hq)) hf.2 ht' (fun x τ m hx => ?_)
        (fun s τ hs => ?_) (fun x hx hxr => ?_) (fun x hx e => hO x hx (Ctx.mark_eq_none.mp e))
      · obtain ⟨m₀, h₀, _⟩ := Ctx.mark_eq_some.mp hx
        exact hT x τ m₀ h₀
      · exact Ctx.mark_eq_some.mpr ⟨.g, hR s τ hs, by simp⟩
      · by_cases hxo : x ∈ Term.varsL (qOuts sig₀ ū)
        · -- an output actual has the value of an output parameter of the callee
          have hv := FlatCall.out_val hf.1 hsig₀' hxo σ
          rw [← params_eq_actuals hlen₀ hcok.linear hpar] at hv
          rw [pick_map] at hv
          obtain ⟨y, hy, e⟩ := List.mem_map.1 hv
          rw [← e]
          obtain ⟨ho, hr⟩ := outParam_obl hcok.linear hy
          exact hbody y ho hr
        · exact hC x (Ctx.isG_of_mark hxo hx) hxr
  | @neg σ q ū G hn _ ih =>
    intro sig ys O Γ hst hcl hf ht hT hR hC hO
    cases ht with
    | neg _ _ ht' =>
      refine ih hst.2 (fun q' hq' => hcl q' ?_) hf.2 ht' hT hR hC hO
      cases q with
      | user => exact .inr hq'
      | builtin => exact hq'
  | @agg σ k d zs q ū G ha _ ih =>
    intro sig ys O Γ hst hcl hf ht hT hR hC hO
    cases ht with
    | @agg _ _ _ _ _ _ _ _ _ τd hfr hnd hq hgr htg hres hdty ht' =>
      refine ih hst.2 (fun q' hq' => hcl q' ?_) hf.2.2 ht' (fun x τ m hx => ?_) (fun s τ hs => ?_)
        (fun x hx hxr => ?_) (fun x hx e => hO x hx (Ctx.mark_eq_none.mp e))
      · cases q with
        | user => exact .inr hq'
        | builtin => exact hq'
      · obtain ⟨m₀, h₀, _⟩ := Ctx.mark_eq_some.mp hx
        exact hT x τ m₀ h₀
      · exact Ctx.mark_eq_some.mpr ⟨.g, hR s τ hs, by simp⟩
      · by_cases hxd : x ∈ d.vars
        · -- the destination is `x`, and its value is `agg(S)`
          have ed := hf.2.1.eq_var hxd
          subst ed
          have hdv : VW P.D Δ τd (σ.app x) := by
            cases hdty with
            | var hΓ => exact hT x _ _ hΓ
          have hpickCase : k = .min ∨ k = .max → (σ.app x).ConstLike := by
            intro hk
            obtain ⟨hgv, S, hcS, hv⟩ := ha
            obtain ⟨w₀, ws, hw, e⟩ := hpk k S _ hk hv
            have hv' : (σ.app x) = w₀ := e.symm
            rw [hv']
            obtain ⟨sig', hps, hqa, rfl⟩ := hq
            obtain ⟨hl, hm⟩ := (Program.collectsIn_exhausted hcS _).1 hw
            obtain ⟨z₁, zs', rfl⟩ : ∃ z₁ zs', zs = z₁ :: zs' := by
              cases zs with
              | nil => simp at hl
              | cons z zs' => exact ⟨z, zs', rfl⟩
            exact aggregated_const hB F hM hst.1 (fun r e => hcl _ (by subst e; exact .inl rfl))
              hf.1 hfr hnd hps hqa hgv (htg z₁ List.mem_cons_self) hT hR hl hm
          generalize zs.map Prod.snd = τs at hres
          cases hres with
          | count => exact hdv.constLike (.inl ⟨_, rfl⟩)
          | sumInt => exact hdv.constLike (.inl ⟨_, rfl⟩)
          | sumRat => exact hdv.constLike (.inl ⟨_, rfl⟩)
          | min => exact hpickCase (.inl rfl)
          | max => exact hpickCase (.inr rfl)
        · exact hC x (Ctx.isG_of_mark hxd hx) hxr

/-- **The atoms of the perfect model of a flat predicate have constants in their output
columns**, in every world and at inputs of the types of its signature. -/
theorem perfect_const (hP : P.Standing13 cls ℓ) (he : P.D.gpuEligible root) :
    ∀ L (r : Ref) sig vs, PReach cls root r.sym → ℓ r.sym < L → HasPredSig P.D (.user r) sig →
      vs.length = sig.length → InpVW P.D Δ sig vs → PerfectModel P cls Δ ℓ r vs →
      ∀ v, v ∈ pick .out (sig.map Prod.fst) vs → v.ConstLike := by
  obtain ⟨ρ, F⟩ := hP.eligible root he
  intro L
  induction L with
  | zero => intro r _ _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ L ih =>
    intro r sig vs hr hrL hps hl hin h v hv
    have hall := (world_levels hP.clauses hP.dataWF hP.builtins hP.aggregates hP.strat
      (Δ := Δ) (Δ' := Δ) (fun _ _ h => h) _ r sig vs (Nat.lt_succ_self _) hps hl hin).2 h
    obtain ⟨sig₀, hsig₀, hi, rfl⟩ := hps
    obtain ⟨sig₁, hsig₁, hF⟩ := F.sig _ hr
    have hsig₀' : P.D.predSig r.sym = some sig₀ := hsig₀
    rw [hsig₀'] at hsig₁
    cases hsig₁
    have hcl := Schema.inst_of_closed (fun e he => (hF e he).1) r.inst
    have hd := (PerfectModel.fixpoint hP.strat r vs).1 h
    cases hd with
    | @call _ _ _ _ c σ' hc hlen hpar hb _ =>
      have hcok := PureClauseOk.inst hP.dataWF hi (hP.clauses.pred r.sym sig₀ hsig₀ c hc)
      rw [hcl] at hcok hall hv
      have hval := params_eq_actuals hlen hcok.linear hpar
      rw [Term.substL_empty] at hval
      rw [← hval, pick_map] at hv
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv
      obtain ⟨ho, hyr⟩ := outParam_obl hcok.linear hy
      refine derives_const hP.clauses hP.dataWF hP.builtins hP.aggPicks F hP.strat (L := ℓ r.sym)
        (fun r' sig' vs' hr' hlt => ih r' sig' vs' hr' (by omega)) hb
        (sig := sig₀) (ys := c.1) ((hP.strat _ c hc).tsubst r.inst)
        (fun q hq => .step hr hc ((Goal.calls_tsubst r.inst c.2 q).1 hq))
        ((F.forms _ sig₀ hr hsig₀' c hc).tsubst r.inst) hcok.typed (fun x τ m hx => ?_)
        (fun s τ hs => relParam_ctx hcok.linear hs)
        (fun x hx hxr => absurd (qparamCtx_isG hx) hxr) (qparamObl_dom _ c.1) y ho hyr
      obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp (Subst.zip_ne_none hlen (qparamCtx_mem hx))
      obtain ⟨e, hmem, hctx⟩ := head_param hcok.arity hu
      rw [hx] at hctx
      simp only [Option.some.injEq, Prod.mk.injEq] at hctx
      obtain ⟨rfl, _⟩ := hctx
      rw [hpar x (by rw [hu]; simp), Subst.app_of_some hu, Term.subst_empty]
      exact hall e u hmem

/-- **Lemma 7(a), the rows are tuples of constants** (§3.6): in a row of `ext(p)(V̄)` every value
outside the relation positions is a constant. -/
theorem extOf_constants (hP : P.Standing13 cls ℓ) {p : Sym} {sig : List (IO × Ty)}
    (hsig : P.D.predSig p = some sig) {ā : List Term} (h : P.ExtOf cls ℓ p ā) :
    ∀ v, v ∈ pick .out (sig.map Prod.fst) ā → v.ConstLike := by
  obtain ⟨he, sig', hsig', hl, hin, hm⟩ := h
  rw [hsig] at hsig'
  cases hsig'
  exact perfect_const hP he _ ⟨p, Inst.id⟩ sig ā .refl (Nat.lt_succ_self _)
    ⟨sig, hsig, instSubst_id, (Schema.inst_id sig).symm⟩ hl hin hm

end Constants

end StreamLog
