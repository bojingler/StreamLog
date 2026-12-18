/-
StreamLog v0.12, §4.3: **Theorem 5(f) for the perfect model, directly** ("names come from
the inputs"), and with it **Lemma 7(b) of v0.12**: the extensions of §3.6 take their
witnesses from the values without names, which are the values of the empty world.

This file is built up in steps. First the term lemmas: a term typed in the empty world
whose variables have values of a world `Δ` has a value of `Δ`, and conversely a typed term
whose instance is a value of `Δ` gives each of its variables a value of `Δ` of its type.
-/
import StreamLog.Theorem5Levels

namespace StreamLog

/-- A value of type `τ` in the world `Δ`: no variable, typed in `Δ` (the universe
`Val_Δ(τ)` of §3.4; `WVal P Δ` is `VW P.D Δ`). -/
def VW (D : Decls) (Δ : NCtx) (τ : Ty) (v : Term) : Prop :=
  (∀ z, z ∉ v.vars) ∧ HasTy D Δ Ctx.empty v τ

theorem Decls.ConInst.functional {D : Decls} {g δ : Sym} {targs τs τs' : List Ty}
    (h : D.ConInst g τs δ targs) (h' : D.ConInst g τs' δ targs) : τs = τs' := by
  obtain ⟨τs₀, πs, hc, hp, _, _, rfl⟩ := h
  obtain ⟨τs₀', πs', hc', hp', _, _, rfl⟩ := h'
  rw [hc] at hc'
  cases hc'
  rw [hp] at hp'
  cases hp'
  rfl

/-- A term of a clause, typed in the empty world, whose variables have values of `Δ` of
their types, has a value of `Δ` of its type. -/
theorem HasTy.vw_subst {D : Decls} {Γ : Ctx} {t : Term} {τ : Ty}
    (h : HasTy D NCtx.empty Γ t τ) {Δ : NCtx} {σ : Subst}
    (hσ : ∀ x, x ∈ t.vars → ∀ τ' m, Γ x = some (τ', m) → VW D Δ τ' (σ.app x)) :
    VW D Δ τ (t.subst σ) := by
  refine ⟨fun z hz => ?_, ?_⟩
  · obtain ⟨x, hx, hzx⟩ := (Term.mem_vars_subst t).1 hz
    obtain ⟨⟨τ', m⟩, hΓ⟩ := Option.ne_none_iff_exists'.mp (h.vars_dom x hx)
    exact (hσ x hx τ' m hΓ).1 z hzx
  · induction h with
    | @var Γ x τ m hx =>
      simp only [Term.subst]
      exact (hσ x (by simp [Term.vars]) τ m hx).2
    | const hc => exact .const hc
    | @con Γ g args τs δ targs hs hl _ ih =>
      simp only [Term.subst]
      refine .con hs (by simpa using hl) (fun p hp => ?_)
      rw [Term.substL_eq_map, List.zip_map_left] at hp
      obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
      exact ih p₀ hp₀ (fun z hz => hσ z (by
        simp only [Term.vars]
        exact Term.mem_varsL.mpr ⟨p₀.1, (List.of_mem_zip hp₀).1, hz⟩))
    | chan hc => simp [NCtx.empty] at hc
    | fut hc => simp [NCtx.empty] at hc
    | sndEnd hc => simp [NCtx.empty] at hc
    | rcvEnd hc => simp [NCtx.empty] at hc
    | @set Γ vs τ hvs hnf _ =>
      simp only [Term.subst]
      have e : Term.substL σ vs = vs := Term.substL_eq_self (fun x hx => by
        obtain ⟨v, hv, hxv⟩ := Term.mem_varsL.mp hx
        exact absurd rfl ((hvs v hv).vars_dom x hxv))
      rw [e]
      exact .set (fun v hv => (hvs v hv).weaken_names (fun n _ h => by simp [NCtx.empty] at h))
        hnf

/-- **Inversion**: a typed term whose instance is a value of `Δ` of its type gives each of its
variables a value of `Δ` of the variable's type. -/
theorem HasTy.vw_inv {D : Decls} {Δ' : NCtx} {Γ : Ctx} {t : Term} {τ : Ty}
    (h : HasTy D Δ' Γ t τ) {Δ : NCtx} {σ : Subst} (hv : VW D Δ τ (t.subst σ)) :
    ∀ x, x ∈ t.vars → ∀ τ' m, Γ x = some (τ', m) → VW D Δ τ' (σ.app x) := by
  intro x hx τ' m hΓ
  refine ⟨fun z hz => hv.1 z ((Term.mem_vars_subst t).2 ⟨x, hx, hz⟩), ?_⟩
  have hty := hv.2
  clear hv
  induction h generalizing x with
  | @var Γ y τ m' hy =>
    simp only [Term.vars, List.mem_singleton] at hx
    subst hx
    rw [hy] at hΓ
    simp only [Option.some.injEq, Prod.mk.injEq] at hΓ
    obtain ⟨rfl, rfl⟩ := hΓ
    simpa [Term.subst] using hty
  | const _ => simp [Term.vars] at hx
  | @con Γ g args τs δ targs hs hl _ ih =>
    simp only [Term.subst] at hty
    cases hty with
    | con hs' hl' hargs =>
      have e := hs.functional hs'
      subst e
      simp only [Term.vars] at hx
      obtain ⟨a, ha, hxa⟩ := Term.mem_varsL.mp hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      have hiτ : i < τs.length := by rw [← hl]; exact hi
      have hp₀ : (args[i], τs[i]) ∈ args.zip τs :=
        List.mem_iff_getElem.mpr ⟨i, by rw [List.length_zip]; exact Nat.lt_min.mpr ⟨hi, hiτ⟩, by simp⟩
      refine ih _ hp₀ x hxa hΓ ?_
      have hp : ((Term.substL σ args)[i]'(by rw [Term.length_substL]; exact hi), τs[i]) ∈
          (Term.substL σ args).zip τs :=
        List.mem_iff_getElem.mpr ⟨i, by rw [List.length_zip, Term.length_substL]; exact Nat.lt_min.mpr ⟨hi, hiτ⟩,
          by simp⟩
      have := hargs _ hp
      simpa [Term.substL_eq_map] using this
  | chan _ => simp [Term.vars] at hx
  | fut _ => simp [Term.vars] at hx
  | sndEnd _ => simp [Term.vars] at hx
  | rcvEnd _ => simp [Term.vars] at hx
  | @set Γ vs τ hvs _ _ =>
    simp only [Term.vars] at hx
    obtain ⟨v, hv, hxv⟩ := Term.mem_varsL.mp hx
    exact absurd rfl ((hvs v hv).vars_dom x hxv)

/-! ### The invariant of the mode argument and the arguments of a query -/

/-- Every variable that is ground in `Γ` has as its value a value of the world `Δ` of the type
that `Γ` gives it. -/
def GInvW (D : Decls) (Δ : NCtx) (Γ : Ctx) (σ : Subst) : Prop :=
  ∀ x τ, Γ x = some (τ, .g) → VW D Δ τ (σ.app x)

section Args

variable {D : Decls} {Δ : NCtx} {Γ : Ctx} {σ : Subst}

/-- A ground term of a clause has a value of `Δ`. -/
theorem HasTy.vw_ground {t : Term} {τ : Ty} (h : HasTy D NCtx.empty Γ t τ) (hg : Γ.gr t)
    (hσ : GInvW D Δ Γ σ) : VW D Δ τ (t.subst σ) :=
  h.vw_subst (fun x hx τ' m hΓ => by
    obtain ⟨τ'', hτ''⟩ := Ctx.isG_iff.mp (hg x hx)
    rw [hΓ] at hτ''
    simp only [Option.some.injEq, Prod.mk.injEq] at hτ''
    obtain ⟨rfl, rfl⟩ := hτ''
    exact hσ x τ' hΓ)

theorem TyL.ground {ts : List Term} {τs : List Ty} (h : TyL D Δ Ctx.empty ts τs) :
    ∀ t, t ∈ ts → ∀ z, z ∉ t.vars := by
  induction h with
  | nil => intro t ht; cases ht
  | cons ht _ ih =>
    intro t' ht' z hz
    rcases List.mem_cons.1 ht' with rfl | ht'
    · exact absurd rfl (ht.vars_dom z hz)
    · exact ih t' ht' z hz

/-- The inputs of a checked query have values of `Δ` of their types. -/
theorem QArgs.inp_tyL {sig : List (IO × Ty)} {ū : List Term} (h : QArgs D NCtx.empty Γ sig ū)
    (hσ : GInvW D Δ Γ σ) :
    TyL D Δ Ctx.empty (pick .inp (sig.map Prod.fst) (Term.substL σ ū))
      (pick .inp (sig.map Prod.fst) (sig.map Prod.snd)) := by
  induction h with
  | nil => exact .nil
  | @cons m₀ τ sig u ū hu hg _ ih =>
    cases m₀ with
    | inp =>
      simp only [List.map_cons, Term.substL, pick, ite_true]
      exact .cons (hu.vw_ground (hg rfl) hσ).2 ih
    | out =>
      simp only [List.map_cons, Term.substL, pick, reduceCtorEq, ite_false]
      exact ih

/-- **The outputs of a query, by inversion**: where its outputs have values of `Δ` of their
types, each variable of an output has a value of `Δ` of its type. -/
theorem QArgs.out_inv {sig : List (IO × Ty)} {ū : List Term} (h : QArgs D NCtx.empty Γ sig ū)
    (hw : TyL D Δ Ctx.empty (pick .out (sig.map Prod.fst) (Term.substL σ ū))
      (pick .out (sig.map Prod.fst) (sig.map Prod.snd))) :
    ∀ x, x ∈ Term.varsL (qOuts sig ū) → ∀ τ m, Γ x = some (τ, m) → VW D Δ τ (σ.app x) := by
  induction h with
  | nil => intro x hx; simp [qOuts, Term.varsL] at hx
  | @cons m₀ τ sig u ū hu _ _ ih =>
    cases m₀ with
    | inp =>
      simp only [List.map_cons, Term.substL, pick, reduceCtorEq, ite_false] at hw
      exact ih hw
    | out =>
      simp only [List.map_cons, Term.substL, pick, ite_true] at hw
      cases hw with
      | cons hty hrest =>
        intro x hx τ' m hΓ
        simp only [qOuts, Term.varsL, List.mem_append] at hx
        rcases hx with hx | hx
        · exact hu.vw_inv ⟨fun z hz => hty.vars_dom z hz rfl, hty⟩ x hx τ' m hΓ
        · exact ih hrest x hx τ' m hΓ

/-- The arguments of a query all ground: each has a value of `Δ` of its column's type. -/
theorem QArgs.all_vw {sig : List (IO × Ty)} {ū : List Term} (h : QArgs D NCtx.empty Γ sig ū)
    (hg : ∀ u, u ∈ ū → Γ.gr u) (hσ : GInvW D Δ Γ σ) :
    ∀ e v, (e, v) ∈ sig.zip (Term.substL σ ū) → VW D Δ e.2 v := by
  induction h with
  | nil => intro e v h; simp at h
  | @cons m₀ τ sig u ū hu _ _ ih =>
    intro e v hev
    simp only [Term.substL, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hev
    rcases hev with ⟨rfl, rfl⟩ | hev
    · exact hu.vw_ground (hg u List.mem_cons_self) hσ
    · exact ih (fun u' hu' => hg u' (List.mem_cons_of_mem _ hu')) e v hev

/-- A parameter of a clause head is mapped to the actual of its position, typed at the type of
the position; an input actual is ground, an output parameter an obligation. -/
theorem qargs_head : ∀ {sig : List (IO × Ty)} {ys : List Var} {ū : List Term} {y : Var}
    {u : Term}, QArgs D Δ Γ sig ū → ys.length = sig.length → Subst.zip ys ū y = some u →
    ∃ (io : IO) (τ : Ty), qparamCtx sig ys y = some (τ, if io = .inp then .g else .u) ∧
      HasTy D Δ Γ u τ ∧
      (io = .inp → Γ.gr u) ∧ (io = .out → qparamObl sig ys y)
  | [], ys, _, _, _, _, hl, hz => by
    cases ys with
    | nil => simp [Subst.zip, Subst.empty] at hz
    | cons => simp at hl
  | _ :: _, [], _, _, _, _, hl, _ => by simp at hl
  | _ :: _, _ :: _, [], _, _, _, _, hz => by simp [Subst.zip, Subst.empty] at hz
  | (io, τ) :: sig, y' :: ys, u' :: ū, y, u, h, hl, hz => by
    cases h with
    | cons hty hgr hrest =>
      by_cases e : y = y'
      · subst e
        simp only [Subst.zip, Subst.upd, ↓reduceIte, Option.some.injEq] at hz
        subst hz
        refine ⟨io, τ, by simp [qparamCtx, Ctx.ext], hty, hgr, fun hio => ?_⟩
        subst hio
        exact Or.inl rfl
      · have hz' : Subst.zip ys ū y = some u := by simpa [Subst.zip, Subst.upd, e] using hz
        obtain ⟨io', τ', hctx, hty', hgr', hobl⟩ := qargs_head hrest (by simpa using hl) hz'
        refine ⟨io', τ', by simp [qparamCtx, Ctx.ext, e, hctx], hty', hgr', fun hio => ?_⟩
        have h₁ := hobl hio
        cases io with
        | inp => exact h₁
        | out => exact Or.inr h₁

/-- A variable of an output actual of a call is in the actual of an output parameter. -/
theorem qOuts_head : ∀ {sig : List (IO × Ty)} {ys : List Var} {ū : List Term} {x : Var},
    ys.length = sig.length → ys.length = ū.length → ys.Nodup →
    x ∈ Term.varsL (qOuts sig ū) →
      ∃ y u, Subst.zip ys ū y = some u ∧ x ∈ u.vars ∧ qparamObl sig ys y
  | [], _, _, _, _, _, _, hx => by simp [qOuts, Term.varsL] at hx
  | _ :: _, [], _, _, hl, _, _, _ => by simp at hl
  | _ :: _, _ :: _, [], _, _, hl, _, _ => by simp at hl
  | (io, τ) :: sig, y' :: ys, u' :: ū, x, hl, hl', hnd, hx => by
    have hnd' := List.nodup_cons.1 hnd
    have shift : ∀ {y u}, Subst.zip ys ū y = some u →
        Subst.zip (y' :: ys) (u' :: ū) y = some u ∧ y ≠ y' := by
      intro y u hz
      have hy : y ∈ ys := Subst.zip_dom ys ū y (by rw [hz]; simp)
      have hne : y ≠ y' := fun e => hnd'.1 (e ▸ hy)
      exact ⟨by simpa [Subst.zip, Subst.upd, hne] using hz, hne⟩
    cases io with
    | out =>
      simp only [qOuts, Term.varsL, List.mem_append] at hx
      rcases hx with hx | hx
      · exact ⟨y', u', by simp [Subst.zip, Subst.upd], hx, Or.inl rfl⟩
      · obtain ⟨y, u, hz, hxu, hobl⟩ :=
          qOuts_head (by simpa using hl) (by simpa using hl') hnd'.2 hx
        exact ⟨y, u, (shift hz).1, hxu, Or.inr hobl⟩
    | inp =>
      simp only [qOuts] at hx
      obtain ⟨y, u, hz, hxu, hobl⟩ := qOuts_head (by simpa using hl) (by simpa using hl') hnd'.2 hx
      exact ⟨y, u, (shift hz).1, hxu, hobl⟩

/-- The inputs of a query whose inputs are ground have values of `Δ`. -/
theorem QArgs.inp_vw {sig : List (IO × Ty)} {ū : List Term} (h : QArgs D NCtx.empty Γ sig ū)
    (hσ : GInvW D Δ Γ σ) :
    ∀ e v, (e, v) ∈ sig.zip (Term.substL σ ū) → e.1 = .inp → VW D Δ e.2 v := by
  induction h with
  | nil => intro e v h; simp at h
  | @cons m₀ τ sig u ū hu hg _ ih =>
    intro e v hev hinp
    simp only [Term.substL, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hev
    rcases hev with ⟨rfl, rfl⟩ | hev
    · exact hu.vw_ground (hg hinp) hσ
    · exact ih e v hev hinp

/-- Columns with values of `Δ` give the typed lists of either mode. -/
theorem allVW_pick : ∀ {sig : List (IO × Ty)} {vs : List Term} (m : IO), sig.length = vs.length →
    (∀ e v, (e, v) ∈ sig.zip vs → VW D Δ e.2 v) →
    TyL D Δ Ctx.empty (pick m (sig.map Prod.fst) vs) (pick m (sig.map Prod.fst) (sig.map Prod.snd))
  | [], [], _, _, _ => .nil
  | (m₀, τ) :: sig, v :: vs, m, hl, h => by
    have ih := allVW_pick (sig := sig) (vs := vs) m (by simpa using hl)
      (fun e w hew => h e w (List.mem_cons_of_mem _ hew))
    by_cases hm : m₀ = m
    · subst hm
      simp only [List.map_cons, pick, ite_true]
      exact .cons (h (m₀, τ) v List.mem_cons_self).2 ih
    · simp only [List.map_cons, pick, hm, ite_false]
      exact ih
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl

end Args

/-! ### Names come from the inputs -/

/-- `agg(S)` is a value of `res(agg, τ̄)` in the world of its tuples (§3.4: `count` and `sum`
give numbers, `min` and `max` an element of a name-free type). A hypothesis on the parameter
`aggregate`, as (B1)–(B4) are on the built-ins. -/
def Program.AggValues (P : Program) : Prop :=
  ∀ (Δ : NCtx) (k : AggKind) (τs : List Ty) (τ : Ty) (S : List (List Term)) (v : Term),
    AggRes P.D k τs τ →
    (∀ w, w ∈ S → w.length = τs.length ∧ ∀ p, p ∈ w.zip τs → VW P.D Δ p.2 p.1) →
    P.aggregate k S = some v → VW P.D Δ τ v

/-- The inputs of `vs` against `sig` are values of `Δ`. -/
def InpVW (D : Decls) (Δ : NCtx) (sig : List (IO × Ty)) (vs : List Term) : Prop :=
  ∀ e v, (e, v) ∈ sig.zip vs → e.1 = .inp → VW D Δ e.2 v

/-- Every column of `vs` is a value of `Δ` of the type of `sig`. -/
def AllVW (D : Decls) (Δ : NCtx) (sig : List (IO × Ty)) (vs : List Term) : Prop :=
  ∀ e v, (e, v) ∈ sig.zip vs → VW D Δ e.2 v

theorem Program.collectsIn_congr_inst {P : Program} {M M' : Interp} {q : PredSym}
    {a : List Term} {n : Nat}
    (h : ∀ w : List Term, w.length = n →
      (P.AtomIn M q (aggInst a w) ↔ P.AtomIn M' q (aggInst a w))) :
    P.collectsIn M q a n = P.collectsIn M' q a n := by
  have hf : P.TupleIn M q a n = P.TupleIn M' q a n :=
    funext fun w => propext (and_congr_right fun hl => h w hl)
  unfold Program.collectsIn
  rw [hf]

variable {P : Program} {cls : Sym → List (List Var × Goal)}

/-- **Names come from the inputs** (§4.3, the direct proof of Theorem 5(f)). A derivation of a
goal of a clause, whose ground variables have values of the world `Δ`, is a derivation with
the witnesses of `Δ` and the negated calls and aggregates read in `M₂`, and gives every
obligation a value of `Δ`: by induction on the derivation, following the mode derivation of
the goal (§2.4). A variable is made ground by an equation with a ground side, by a call
(whose outputs come from its inputs, by induction), by a built-in (B4), or by an aggregate
(a value of its result type); a negated call makes nothing ground. `M₁` and `M₂` agree on the
atoms whose inputs are values of `Δ`, and the atoms of `M₂` with such inputs have values of
`Δ` in every column: the induction hypothesis for the levels below. -/
theorem derives_world (hok : P.ClausesOk cls) (hD : P.D.DataWF) (hB : BuiltinsOk P)
    (hAV : P.AggValues) {Δ : NCtx} {W₁ W₂ : Ty → Term → Prop}
    (hW : ∀ τ v, W₁ τ v → VW P.D Δ τ v → W₂ τ v) {M₁ M₂ : Interp}
    (hM : ∀ q vs sig, HasPredSig P.D q sig → vs.length = sig.length → InpVW P.D Δ sig vs →
      (P.AtomIn M₁ q vs ↔ P.AtomIn M₂ q vs))
    (hT : ∀ q vs sig, HasPredSig P.D q sig → vs.length = sig.length → InpVW P.D Δ sig vs →
      P.AtomIn M₂ q vs → AllVW P.D Δ sig vs) :
    ∀ {σ : Subst} {G : Goal}, Derives (P.withModel M₁) cls W₁ σ G →
      ∀ {O : VSet} {Γ : Ctx}, PTyped P.D NCtx.empty O Γ G → GInvW P.D Δ Γ σ →
        (∀ x, O x → Γ x ≠ none) →
        Derives (P.withModel M₂) cls W₂ σ G ∧
          ∀ x τ m, O x → Γ x = some (τ, m) → VW P.D Δ τ (σ.app x) := by
  intro σ G h
  induction h with
  | nil =>
    intro O Γ ht hσ _
    cases ht with
    | nil hO =>
      refine ⟨.nil, fun x τ m hx hm => ?_⟩
      obtain ⟨τ', hτ'⟩ := Ctx.isG_iff.mp (hO x hx)
      rw [hm] at hτ'
      simp only [Option.some.injEq, Prod.mk.injEq] at hτ'
      obtain ⟨rfl, rfl⟩ := hτ'
      exact hσ x τ hm
  | @unify σ t₁ t₂ G heq _ ih =>
    intro O Γ ht hσ hO
    cases ht with
    | @unify _ _ _ _ τu _ hty₁ hty₂ ht' =>
      have hσ' : GInvW P.D Δ (Γ.markEq t₁ t₂) σ := by
        intro x τ hx
        unfold Ctx.markEq at hx
        by_cases hgr : (Γ.grB t₁ || Γ.grB t₂) = true
        · simp only [hgr, ↓reduceIte] at hx
          obtain ⟨m₀, hm₀, hm⟩ := Ctx.mark_eq_some.mp hx
          by_cases hin : x ∈ t₁.vars ++ t₂.vars
          · have hval₁ : VW P.D Δ τu (t₁.subst σ) := by
              rcases Bool.or_eq_true_iff.mp hgr with hg | hg
              · exact hty₁.vw_ground (Ctx.grB_iff.mp hg) hσ
              · rw [heq]; exact hty₂.vw_ground (Ctx.grB_iff.mp hg) hσ
            rcases List.mem_append.1 hin with hin | hin
            · exact hty₁.vw_inv hval₁ x hin τ m₀ hm₀
            · exact hty₂.vw_inv (by rw [← heq]; exact hval₁) x hin τ m₀ hm₀
          · simp only [hin, ↓reduceIte] at hm
            subst hm
            exact hσ x τ hm₀
        · simp only [hgr, Bool.false_eq_true, ↓reduceIte] at hx
          exact hσ x τ hx
      have hO' : ∀ x, O x → (Γ.markEq t₁ t₂) x ≠ none := by
        intro x hx
        unfold Ctx.markEq
        split
        · exact fun e => hO x hx (Ctx.mark_eq_none.mp e)
        · exact hO x hx
      obtain ⟨hd, hobl⟩ := ih ht' hσ' hO'
      refine ⟨.unify heq hd, fun x τ m hx hm => ?_⟩
      obtain ⟨m', hm'⟩ := Ctx.markEq_some (t₁ := t₁) (t₂ := t₂) hm
      exact hobl x τ m' hx hm'
  | @ex σ x τ G v hv _ ih =>
    intro O Γ ht hσ hO
    cases ht with
    | ex hx ht' =>
      have hσ' : GInvW P.D Δ (Γ.ext x τ .u) (σ.upd x v) := by
        intro y τ' hy
        by_cases hyx : y = x
        · subst hyx; simp [Ctx.ext] at hy
        · have : Γ y = some (τ', .g) := by simpa [Ctx.ext, hyx] using hy
          rw [Subst.app_upd_ne _ hyx]
          exact hσ y τ' this
      have hO' : ∀ y, (O y ∨ y = x) → (Γ.ext x τ .u) y ≠ none := by
        intro y hy
        by_cases hyx : y = x
        · simp [Ctx.ext, hyx]
        · rcases hy with hy | hy
          · simpa [Ctx.ext, hyx] using hO y hy
          · exact absurd hy hyx
      obtain ⟨hd, hobl⟩ := ih ht' hσ' hO'
      have hvx : VW P.D Δ τ v := by
        have := hobl x τ .u (Or.inr rfl) (by simp [Ctx.ext])
        rwa [Subst.app_upd_self] at this
      refine ⟨.ex v (hW τ v hv hvx) hd, fun y τ' m hy hm => ?_⟩
      have hyx : y ≠ x := fun e => hO y hy (e ▸ hx)
      have := hobl y τ' m (Or.inl hy) (by simp [Ctx.ext, hyx, hm])
      rwa [Subst.app_upd_ne _ hyx] at this
  | @builtin σ b ū G sch hb hc _ ih =>
    intro O Γ ht hσ hO
    cases ht with
    | call hq ht' =>
      obtain ⟨sig, ⟨sch', hsch', s, hs, rfl⟩, hqa, rfl⟩ := hq
      have hb' : P.D.builtinSig b = some sch := hb
      rw [hb'] at hsch'
      cases hsch'
      have hbo := hB b sch hb'
      have hmodes : (Schema.inst sch s).map Prod.fst = sch.modes := by
        simp [Schema.inst, Schema.modes]
      have hin := hqa.inp_tyL hσ
      rw [hmodes] at hin
      have hcomp : pick .out sch.modes (Term.substL σ ū) ∈
          P.completions b (pick .inp sch.modes (Term.substL σ ū)) := (hbo.complete _ _).2 hc
      have hout := hbo.typed (Schema.inst sch s) ⟨s, hs, rfl⟩ Δ _ _ hin hcomp
      have hσ' : GInvW P.D Δ (Γ.mark (Term.varsL (qOuts (Schema.inst sch s) ū))) σ := by
        intro x τ hx
        obtain ⟨m₀, hm₀, hm⟩ := Ctx.mark_eq_some.mp hx
        by_cases hxo : x ∈ Term.varsL (qOuts (Schema.inst sch s) ū)
        · exact hqa.out_inv (by rw [hmodes]; exact hout) x hxo τ m₀ hm₀
        · simp only [hxo, ↓reduceIte] at hm
          subst hm
          exact hσ x τ hm₀
      have hO' : ∀ x, O x → (Γ.mark (Term.varsL (qOuts (Schema.inst sch s) ū))) x ≠ none :=
        fun x hx e => hO x hx (Ctx.mark_eq_none.mp e)
      obtain ⟨hd, hobl⟩ := ih ht' hσ' hO'
      refine ⟨.builtin hb hc hd, fun x τ m hx hm => ?_⟩
      obtain ⟨m', hm'⟩ := Ctx.mark_some (xs := Term.varsL (qOuts (Schema.inst sch s) ū)) hm
      exact hobl x τ m' hx hm'
  | @call σ p ū G c σ' hc hlen₀ hpar _ _ ihb ihg =>
    intro O Γ ht hσ hO
    cases ht with
    | call hq ht' =>
      obtain ⟨sig, ⟨sig₀, hsig₀, hinst, rfl⟩, hqa, rfl⟩ := hq
      have hcok' : PureClauseOk P.D (Schema.inst sig₀ p.inst) c.1 (c.2.tsubst p.inst) :=
        PureClauseOk.inst hD hinst (hok.pred p.sym sig₀ hsig₀ c hc)
      -- the head: an input parameter has the value of its actual, a value of `Δ`
      have hσh : GInvW P.D Δ (qparamCtx (Schema.inst sig₀ p.inst) c.1) σ' := by
        intro y τ hy
        have hyc : y ∈ c.1 := qparamCtx_mem hy
        obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp (Subst.zip_ne_none hlen₀ hyc)
        obtain ⟨io, τ', hctx, hty, hgr, _⟩ := qargs_head hqa hcok'.arity hu
        rw [hy] at hctx
        simp only [Option.some.injEq, Prod.mk.injEq] at hctx
        obtain ⟨rfl, hmode⟩ := hctx
        have hio : io = .inp := by
          cases io with
          | inp => rfl
          | out => simp at hmode
        rw [hpar y (by rw [hu]; simp), Subst.app_of_some hu]
        exact hty.vw_ground (hgr hio) hσ
      obtain ⟨hdb, hparams⟩ := ihb hcok'.typed hσh (qparamObl_dom _ c.1)
      -- the continuation: a variable of an output actual has the value of an output parameter
      have hσ' : GInvW P.D Δ (Γ.mark (Term.varsL (qOuts (Schema.inst sig₀ p.inst) ū))) σ := by
        intro x τ hx
        obtain ⟨m₀, hm₀, hm⟩ := Ctx.mark_eq_some.mp hx
        by_cases hxo : x ∈ Term.varsL (qOuts (Schema.inst sig₀ p.inst) ū)
        · obtain ⟨y, u, hu, hxu, hobl⟩ := qOuts_head hcok'.arity hlen₀ hcok'.linear hxo
          obtain ⟨io, τ', hctx, hty, _, _⟩ := qargs_head hqa hcok'.arity hu
          have hw := hparams y τ' _ hobl hctx
          rw [hpar y (by rw [hu]; simp), Subst.app_of_some hu] at hw
          exact hty.vw_inv hw x hxu τ m₀ hm₀
        · simp only [hxo, ↓reduceIte] at hm
          subst hm
          exact hσ x τ hm₀
      have hO' : ∀ x, O x → (Γ.mark (Term.varsL (qOuts (Schema.inst sig₀ p.inst) ū))) x ≠ none :=
        fun x hx e => hO x hx (Ctx.mark_eq_none.mp e)
      obtain ⟨hdg, hobl⟩ := ihg ht' hσ' hO'
      refine ⟨.call σ' hc hlen₀ hpar hdb hdg, fun x τ m hx hm => ?_⟩
      obtain ⟨m', hm'⟩ := Ctx.mark_some (xs := Term.varsL (qOuts (Schema.inst sig₀ p.inst) ū)) hm
      exact hobl x τ m' hx hm'
  | @neg σ q ū G hn _ ih =>
    intro O Γ ht hσ hO
    cases ht with
    | neg hq hgr ht' =>
      obtain ⟨hd, hobl⟩ := ih ht' hσ hO
      refine ⟨.neg ⟨hn.1, ?_⟩ hd, hobl⟩
      obtain ⟨sig, hps, hqa, _⟩ := hq
      have hall := hqa.all_vw hgr hσ
      have hiff := hM q (Term.substL σ ū) sig hps
        (by rw [Term.length_substL]; exact hqa.length_eq.symm) (fun e v hev _ => hall e v hev)
      show P.negatesIn M₂ q (Term.substL σ ū) = .exhausted
      rw [Program.negatesIn_exhausted, ← hiff]
      exact Program.negatesIn_exhausted.1 hn.2
  | @agg σ k d zs q ū G ha _ ih =>
    intro O Γ ht hσ hO
    cases ht with
    | agg hfr hnd hq hgr htg hres hdty ht' =>
      obtain ⟨hgv, S, hc, hv⟩ := ha
      obtain ⟨sig, hps, hqa, rfl⟩ := hq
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
      -- at a tuple `w`, the atom is `ū` under `θ w`, which is `σ` on the group
      let θ : List Term → Subst := fun w => (σ.eraseL (zs.map Prod.fst)).comp (Subst.zip (zs.map Prod.fst) w)
      have hinst : ∀ w : List Term, w.length = zs.length →
          aggInst (canonAtom (zs.map Prod.fst) (Term.substL (σ.eraseL (zs.map Prod.fst)) ū)) w =
            Term.substL (θ w) ū := by
        intro w hl
        rw [aggInst_canon hnd (by rw [hl, hlxs]) hvx, Term.substL_comp]
      have hθ : ∀ w : List Term, GInvW P.D Δ (Γ.extL zs) (θ w) := by
        intro w x τ hx
        have hxz : x ∉ zs.map Prod.fst := by
          intro hxz
          obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hxz
          rw [Ctx.extL_mem Γ zs hnd hz] at hx
          simp at hx
        rw [Ctx.extL_not_mem Γ zs hxz] at hx
        have hvw := hσ x τ hx
        have e : (θ w).app x = σ.app x := by
          show ((σ.eraseL (zs.map Prod.fst)).comp (Subst.zip (zs.map Prod.fst) w)).app x = _
          rw [Subst.app_comp]
          have e₁ : (σ.eraseL (zs.map Prod.fst)).app x = σ.app x := by
            simp [Subst.app, Subst.eraseL_not_mem hxz]
          rw [e₁]
          exact Term.subst_eq_self (fun z hz => absurd hz (hvw.1 z))
        rw [e]
        exact hvw
      have hlen : sig.length = ū.length := hqa.length_eq
      -- the two readings of the aggregate are the same: its atom's inputs are values of `Δ`
      have hcoll : P.collectsIn M₁ q
          (canonAtom (zs.map Prod.fst) (Term.substL (σ.eraseL (zs.map Prod.fst)) ū)) zs.length =
          P.collectsIn M₂ q
          (canonAtom (zs.map Prod.fst) (Term.substL (σ.eraseL (zs.map Prod.fst)) ū)) zs.length := by
        refine Program.collectsIn_congr_inst (fun w hl => ?_)
        rw [hinst w hl]
        exact hM q _ sig hps (by rw [Term.length_substL]; exact hlen.symm) (hqa.inp_vw (hθ w))
      have hc₂ : P.collectsIn M₂ q
          (canonAtom (zs.map Prod.fst) (Term.substL (σ.eraseL (zs.map Prod.fst)) ū)) zs.length =
          .exhausted S := by rw [← hcoll]; exact hc
      -- the tuples of `M₂` have values of `Δ`, by inversion through the outputs of the atom
      have hS : ∀ w, w ∈ S → w.length = (zs.map Prod.snd).length ∧
          ∀ p, p ∈ w.zip (zs.map Prod.snd) → VW P.D Δ p.2 p.1 := by
        intro w hw
        obtain ⟨hl, hm⟩ := (Program.collectsIn_exhausted hc₂ w).1 hw
        rw [hinst w hl] at hm
        have hall := hT q _ sig hps (by rw [Term.length_substL]; exact hlen.symm)
          (hqa.inp_vw (hθ w)) hm
        have hout := hqa.out_inv (allVW_pick .out (by rw [Term.length_substL]; exact hlen) hall)
        refine ⟨by rw [hl, List.length_map], fun p hp => ?_⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
        have hiz : i < zs.length := by simp at hi; omega
        have hiw : i < w.length := by simp at hi; omega
        simp only [List.getElem_zip, List.getElem_map]
        have hz : zs[i] ∈ zs := List.getElem_mem hiz
        have hmem : zs[i].1 ∈ Term.varsL (qOuts sig ū) :=
          Ctx.mem_of_isG_mark (Ctx.extL_mem Γ zs hnd hz) (htg _ hz)
        have hvw := hout zs[i].1 hmem zs[i].2 .u (Ctx.extL_mem Γ zs hnd hz)
        have e : (θ w).app zs[i].1 = w[i] := by
          show ((σ.eraseL (zs.map Prod.fst)).comp (Subst.zip (zs.map Prod.fst) w)).app zs[i].1 = _
          rw [Subst.app_comp]
          have hxs : zs[i].1 ∈ zs.map Prod.fst := List.mem_map_of_mem hz
          have e₁ : (σ.eraseL (zs.map Prod.fst)).app zs[i].1 = .var zs[i].1 := by
            simp [Subst.app, Subst.eraseL_mem hxs]
          rw [e₁]
          simp only [Term.subst]
          have := Subst.zip_app_get (zs.map Prod.fst) w hnd i (by rw [hlxs]; exact hiz) hiw
          simpa using this
        rw [e] at hvw
        exact hvw
      -- so the destination has a value of `Δ`, and so have its variables
      have hdv := hAV Δ k _ _ S _ hres hS hv
      have hσ' : GInvW P.D Δ (Γ.mark d.vars) σ := by
        intro x τ' hx
        obtain ⟨m₀, hm₀, hm⟩ := Ctx.mark_eq_some.mp hx
        by_cases hxd : x ∈ d.vars
        · exact hdty.vw_inv hdv x hxd τ' m₀ hm₀
        · simp only [hxd, ↓reduceIte] at hm
          subst hm
          exact hσ x τ' hm₀
      have hO' : ∀ x, O x → (Γ.mark d.vars) x ≠ none :=
        fun x hx e => hO x hx (Ctx.mark_eq_none.mp e)
      obtain ⟨hd, hobl⟩ := ih ht' hσ' hO'
      refine ⟨.agg ⟨hgv, S, hc₂, hv⟩ hd, fun x τ' m hx hm => ?_⟩
      obtain ⟨m', hm'⟩ := Ctx.mark_some (xs := d.vars) hm
      exact hobl x τ' m' hx hm'

/-! ### Atoms of the model: their outputs are values of the world of their inputs -/

/-- A parameter of a clause head and the value of its column. -/
theorem head_param : ∀ {sig : List (IO × Ty)} {ys : List Var} {vs : List Term} {y : Var}
    {v : Term}, ys.length = sig.length → Subst.zip ys vs y = some v →
    ∃ e, (e, v) ∈ sig.zip vs ∧ qparamCtx sig ys y = some (e.2, if e.1 = .inp then .g else .u)
  | [], ys, _, _, _, hl, hz => by
    cases ys with
    | nil => simp [Subst.zip, Subst.empty] at hz
    | cons => simp at hl
  | _ :: _, [], _, _, _, hl, _ => by simp at hl
  | _ :: _, _ :: _, [], _, _, _, hz => by simp [Subst.zip, Subst.empty] at hz
  | (io, τ) :: sig, y' :: ys, v' :: vs, y, v, hl, hz => by
    by_cases e : y = y'
    · subst e
      simp only [Subst.zip, Subst.upd, ↓reduceIte, Option.some.injEq] at hz
      subst hz
      exact ⟨(io, τ), by simp, by simp [qparamCtx, Ctx.ext]⟩
    · have hz' : Subst.zip ys vs y = some v := by simpa [Subst.zip, Subst.upd, e] using hz
      obtain ⟨e', hmem, hctx⟩ := head_param (by simpa using hl) hz'
      exact ⟨e', List.mem_cons_of_mem _ hmem, by simp [qparamCtx, Ctx.ext, e, hctx]⟩

/-- The column of a clause head at a position, and its parameter. -/
theorem head_pos : ∀ {sig : List (IO × Ty)} {ys : List Var} {vs : List Term} {e : IO × Ty}
    {v : Term}, ys.Nodup → ys.length = sig.length → (e, v) ∈ sig.zip vs →
    ∃ y, Subst.zip ys vs y = some v ∧
      qparamCtx sig ys y = some (e.2, if e.1 = .inp then .g else .u) ∧
      (e.1 = .out → qparamObl sig ys y)
  | [], _, _, _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, _, _, hl, _ => by simp at hl
  | _ :: _, _ :: _, [], _, _, _, _, h => by simp at h
  | (io, τ) :: sig, y' :: ys, v' :: vs, e, v, hnd, hl, h => by
    have hnd' := List.nodup_cons.1 hnd
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · refine ⟨y', by simp [Subst.zip, Subst.upd], by simp [qparamCtx, Ctx.ext], fun hio => ?_⟩
      simp only at hio
      subst hio
      exact Or.inl rfl
    · obtain ⟨y, hz, hctx, hobl⟩ := head_pos hnd'.2 (by simpa using hl) h
      have hy : y ∈ ys := Subst.zip_dom ys vs y (by rw [hz]; simp)
      have hne : y ≠ y' := fun e => hnd'.1 (e ▸ hy)
      refine ⟨y, by simpa [Subst.zip, Subst.upd, hne] using hz,
        by simp [qparamCtx, Ctx.ext, hne, hctx], fun hio => ?_⟩
      have h₁ := hobl hio
      cases io with
      | inp => exact h₁
      | out => exact Or.inr h₁

section Builtins

variable {D : Decls} {Δ : NCtx}

theorem inpVW_pick : ∀ {sig : List (IO × Ty)} {vs : List Term}, sig.length = vs.length →
    InpVW D Δ sig vs →
    TyL D Δ Ctx.empty (pick .inp (sig.map Prod.fst) vs)
      (pick .inp (sig.map Prod.fst) (sig.map Prod.snd))
  | [], [], _, _ => .nil
  | (m₀, τ) :: sig, v :: vs, hl, h => by
    have ih := inpVW_pick (sig := sig) (vs := vs) (by simpa using hl)
      (fun e w hew he => h e w (List.mem_cons_of_mem _ hew) he)
    cases m₀ with
    | inp =>
      simp only [List.map_cons, pick, ite_true]
      exact .cons (h (.inp, τ) v List.mem_cons_self rfl).2 ih
    | out =>
      simp only [List.map_cons, pick, reduceCtorEq, ite_false]
      exact ih
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem allVW_of_picks : ∀ {sig : List (IO × Ty)} {vs : List Term}, sig.length = vs.length →
    InpVW D Δ sig vs →
    TyL D Δ Ctx.empty (pick .out (sig.map Prod.fst) vs)
      (pick .out (sig.map Prod.fst) (sig.map Prod.snd)) →
    AllVW D Δ sig vs
  | [], [], _, _, _ => fun _ _ h => by simp at h
  | (m₀, τ) :: sig, v :: vs, hl, hin, hout => by
    intro e w hew
    simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hew
    cases m₀ with
    | inp =>
      simp only [List.map_cons, pick, reduceCtorEq, ite_false] at hout
      rcases hew with ⟨rfl, rfl⟩ | hew
      · exact hin _ _ List.mem_cons_self rfl
      · exact allVW_of_picks (by simpa using hl)
          (fun e' w' h' he => hin e' w' (List.mem_cons_of_mem _ h') he) hout e w hew
    | out =>
      simp only [List.map_cons, pick, ite_true] at hout
      cases hout with
      | cons hty hrest =>
        rcases hew with ⟨rfl, rfl⟩ | hew
        · exact ⟨fun z hz => hty.vars_dom z hz rfl, hty⟩
        · exact allVW_of_picks (by simpa using hl)
            (fun e' w' h' he => hin e' w' (List.mem_cons_of_mem _ h') he) hrest e w hew
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl

end Builtins

/-- A built-in atom whose inputs are values of `Δ` has values of `Δ` in every column (B2, B4). -/
theorem builtin_allVW {P : Program} (hB : BuiltinsOk P) {Δ : NCtx} {b : Sym}
    {sig : List (IO × Ty)} {vs : List Term} (hps : HasPredSig P.D (.builtin b) sig)
    (hl : vs.length = sig.length) (hin : InpVW P.D Δ sig vs) (hi : P.interp b vs) :
    AllVW P.D Δ sig vs := by
  obtain ⟨sch, hsch, s, hs, rfl⟩ := hps
  have hbo := hB b sch hsch
  have hmodes : (Schema.inst sch s).map Prod.fst = sch.modes := by simp [Schema.inst, Schema.modes]
  have hls : vs.length = sch.length := by rw [hl]; simp [Schema.inst]
  have hcomp : pick .out sch.modes vs ∈ P.completions b (pick .inp sch.modes vs) :=
    (hbo.complete _ _).2 ⟨vs, hi, hls, rfl, rfl⟩
  have hinp := inpVW_pick hl.symm hin
  rw [hmodes] at hinp
  have hout := hbo.typed (Schema.inst sch s) ⟨s, hs, rfl⟩ Δ _ _ hinp hcomp
  exact allVW_of_picks hl.symm hin (by rw [hmodes]; exact hout)

/-! ### By levels -/

/-- The atoms of `M` of the predicates below the level `L`. -/
def Interp.below (M : Interp) (ℓ : Sym → Nat) (L : Nat) : Interp :=
  fun r vs => ℓ r.sym < L ∧ M r vs

/-- **An atom of the model moves between worlds**: an atom whose inputs are values of `Δ`,
derived with witnesses `W₁` and negated calls and aggregates read in `M₁`, is derived with
`W₂` and `M₂`, and all its columns are values of `Δ`. -/
theorem atom_world (hok : P.ClausesOk cls) (hD : P.D.DataWF) (hB : BuiltinsOk P)
    (hAV : P.AggValues) {Δ : NCtx} {W₁ W₂ : Ty → Term → Prop}
    (hW : ∀ τ v, W₁ τ v → VW P.D Δ τ v → W₂ τ v) {M₁ M₂ : Interp}
    (hM : ∀ q vs sig, HasPredSig P.D q sig → vs.length = sig.length → InpVW P.D Δ sig vs →
      (P.AtomIn M₁ q vs ↔ P.AtomIn M₂ q vs))
    (hT : ∀ q vs sig, HasPredSig P.D q sig → vs.length = sig.length → InpVW P.D Δ sig vs →
      P.AtomIn M₂ q vs → AllVW P.D Δ sig vs)
    {r : Ref} {sig : List (IO × Ty)} {vs : List Term} (hps : HasPredSig P.D (.user r) sig)
    (hin : InpVW P.D Δ sig vs)
    (h : Derives (P.withModel M₁) cls W₁ Subst.empty (.call (.user r) vs .nil)) :
    Derives (P.withModel M₂) cls W₂ Subst.empty (.call (.user r) vs .nil) ∧
      AllVW P.D Δ sig vs := by
  obtain ⟨sig₀, hsig₀, hinst, rfl⟩ := hps
  cases h with
  | @call _ _ _ _ c σ' hc hlen hpar hbody _ =>
    have hcok' : PureClauseOk P.D (Schema.inst sig₀ r.inst) c.1 (c.2.tsubst r.inst) :=
      PureClauseOk.inst hD hinst (hok.pred r.sym sig₀ hsig₀ c hc)
    have hval : ∀ y v, Subst.zip c.1 vs y = some v → σ'.app y = v := by
      intro y v hz
      rw [hpar y (by rw [hz]; simp), Subst.app_of_some hz, Term.subst_empty]
    have hσh : GInvW P.D Δ (qparamCtx (Schema.inst sig₀ r.inst) c.1) σ' := by
      intro y τ hy
      obtain ⟨v, hz⟩ := Option.ne_none_iff_exists'.mp (Subst.zip_ne_none hlen (qparamCtx_mem hy))
      obtain ⟨e, hmem, hctx⟩ := head_param hcok'.arity hz
      rw [hy] at hctx
      simp only [Option.some.injEq, Prod.mk.injEq] at hctx
      obtain ⟨rfl, hmode⟩ := hctx
      have hio : e.1 = .inp := by
        cases h₁ : e.1 with
        | inp => rfl
        | out => rw [h₁] at hmode; simp at hmode
      rw [hval y v hz]
      exact hin e v hmem hio
    obtain ⟨hd, hobl⟩ := derives_world hok hD hB hAV hW hM hT hbody hcok'.typed hσh
      (qparamObl_dom _ c.1)
    refine ⟨.call σ' hc hlen hpar hd .nil, fun e v hev => ?_⟩
    cases hio : e.1 with
    | inp => exact hin e v hev hio
    | out =>
      obtain ⟨y, hz, hctx, hobl'⟩ := head_pos hcok'.linear hcok'.arity hev
      have := hobl y e.2 _ (hobl' hio) hctx
      rwa [hval y v hz] at this

/-- **World independence by levels.** For `Δ ⊆ Δ'`, an atom of a predicate below `L` whose
inputs are values of `Δ` is in the perfect model of `Δ'` iff it is in that of `Δ`, and then
all its columns are values of `Δ`. -/
theorem world_levels (hok : P.ClausesOk cls) (hD : P.D.DataWF) (hB : BuiltinsOk P)
    (hAV : P.AggValues) {ℓ : Sym → Nat} (hs : Stratified cls ℓ) {Δ Δ' : NCtx}
    (hΔ : ∀ n τ, Δ n = some τ → Δ' n = some τ) :
    ∀ L (r : Ref) (sig : List (IO × Ty)) (vs : List Term), ℓ r.sym < L →
      HasPredSig P.D (.user r) sig → vs.length = sig.length → InpVW P.D Δ sig vs →
      (PerfectModel P cls Δ' ℓ r vs ↔ PerfectModel P cls Δ ℓ r vs) ∧
        (PerfectModel P cls Δ ℓ r vs → AllVW P.D Δ sig vs) := by
  intro L
  induction L with
  | zero => intro r _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ L ih =>
    intro r sig vs hr hps hl hin
    have hagree : ∀ q vs' sig', HasPredSig P.D q sig' → vs'.length = sig'.length →
        InpVW P.D Δ sig' vs' →
        (P.AtomIn ((PerfectModel P cls Δ' ℓ).below ℓ (ℓ r.sym)) q vs' ↔
          P.AtomIn ((PerfectModel P cls Δ ℓ).below ℓ (ℓ r.sym)) q vs') := by
      intro q vs' sig' hps' hl' hin'
      cases q with
      | builtin b => exact Iff.rfl
      | user r' =>
        show (ℓ r'.sym < ℓ r.sym ∧ _) ↔ (ℓ r'.sym < ℓ r.sym ∧ _)
        by_cases hlt : ℓ r'.sym < ℓ r.sym
        · exact and_congr_right fun _ => (ih r' sig' vs' (by omega) hps' hl' hin').1
        · exact ⟨fun h => absurd h.1 hlt, fun h => absurd h.1 hlt⟩
    have hT₂ : ∀ q vs' sig', HasPredSig P.D q sig' → vs'.length = sig'.length →
        InpVW P.D Δ sig' vs' → P.AtomIn ((PerfectModel P cls Δ ℓ).below ℓ (ℓ r.sym)) q vs' →
        AllVW P.D Δ sig' vs' := by
      intro q vs' sig' hps' hl' hin' h
      cases q with
      | builtin b => exact builtin_allVW hB hps' hl' hin' h
      | user r' => exact (ih r' sig' vs' (by have := h.1; omega) hps' hl' hin').2 h.2
    have hT₁ : ∀ q vs' sig', HasPredSig P.D q sig' → vs'.length = sig'.length →
        InpVW P.D Δ sig' vs' → P.AtomIn ((PerfectModel P cls Δ' ℓ).below ℓ (ℓ r.sym)) q vs' →
        AllVW P.D Δ sig' vs' :=
      fun q vs' sig' hps' hl' hin' h => hT₂ q vs' sig' hps' hl' hin'
        ((hagree q vs' sig' hps' hl' hin').1 h)
    have hlev : ∀ X : NCtx, PerfectModel P cls X ℓ r vs ↔
        ModelAt (P.withModel ((PerfectModel P cls X ℓ).below ℓ (ℓ r.sym))) cls X r vs := by
      intro X
      rw [PerfectModel.fixpoint hs r vs]
      exact ModelAt.level hs (fun r' hr' ws => ⟨fun h => ⟨hr', h⟩, fun h => h.2⟩)
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
    · exact (hlev Δ).2 (atom_world hok hD hB hAV (W₁ := WVal P Δ') (W₂ := WVal P Δ)
        (fun _ _ _ hv => hv) hagree hT₂ hps hin ((hlev Δ').1 h)).1
    · exact (hlev Δ').2 (atom_world hok hD hB hAV (W₁ := WVal P Δ) (W₂ := WVal P Δ')
        (fun _ _ _ hv => ⟨hv.1, hv.2.weaken_names hΔ⟩)
        (fun q vs' sig' a b c => (hagree q vs' sig' a b c).symm) hT₁ hps hin ((hlev Δ).1 h)).1
    · exact (atom_world hok hD hB hAV (W₁ := WVal P Δ) (W₂ := WVal P Δ)
        (fun _ _ _ hv => hv) (fun _ _ _ _ _ _ => Iff.rfl) hT₂ hps hin ((hlev Δ).1 h)).2

/-- **Theorem 5(f) of v0.12 (World independence of the perfect model).** For `Δ ⊆ Δ'` and an
atom whose inputs are values of `Δ`, membership in the perfect models of `Δ` and `Δ'` agrees;
names allocated later never change the truth of an atom that does not mention them (§4.3,
proved directly: names come from the inputs). -/
theorem theorem5_f_v12 (hok : P.ClausesOk cls) (hD : P.D.DataWF) (hB : BuiltinsOk P)
    (hAV : P.AggValues) {ℓ : Sym → Nat} (hs : Stratified cls ℓ) {Δ Δ' : NCtx}
    (hΔ : ∀ n τ, Δ n = some τ → Δ' n = some τ) {r : Ref} {sig : List (IO × Ty)}
    {vs : List Term} (hps : HasPredSig P.D (.user r) sig) (hl : vs.length = sig.length)
    (hin : InpVW P.D Δ sig vs) :
    PerfectModel P cls Δ' ℓ r vs ↔ PerfectModel P cls Δ ℓ r vs :=
  (world_levels hok hD hB hAV hs hΔ (ℓ r.sym + 1) r sig vs (Nat.lt_succ_self _) hps hl hin).1

/-- **Lemma 7(b) of v0.12 (Adequacy of the extensions).** The extension of §3.6 takes the
witnesses of its clause instances from the values without names, which are the values of
the empty world, and is built level by level: it is `PerfectModel P cls NCtx.empty ℓ`. For
an atom whose inputs are values without names (the relation arguments of an eligible
predicate, sets over row types), it is in the extension iff it is in the model of any world
`Δ`, and its columns are then values without names. -/
theorem lemma7_v12 (hok : P.ClausesOk cls) (hD : P.D.DataWF) (hB : BuiltinsOk P)
    (hAV : P.AggValues) {ℓ : Sym → Nat} (hs : Stratified cls ℓ) (Δ : NCtx) {r : Ref}
    {sig : List (IO × Ty)} {vs : List Term} (hps : HasPredSig P.D (.user r) sig)
    (hl : vs.length = sig.length) (hin : InpVW P.D NCtx.empty sig vs) :
    (PerfectModel P cls Δ ℓ r vs ↔ PerfectModel P cls NCtx.empty ℓ r vs) ∧
      (PerfectModel P cls NCtx.empty ℓ r vs → AllVW P.D NCtx.empty sig vs) :=
  world_levels hok hD hB hAV hs (Δ' := Δ) (fun _ _ h => by simp [NCtx.empty] at h)
    (ℓ r.sym + 1) r sig vs (Nat.lt_succ_self _) hps hl hin

end StreamLog
