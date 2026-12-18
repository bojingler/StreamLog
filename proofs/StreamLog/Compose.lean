/-
StreamLog v0.10.1, §4.2: composition.

* Lemma 2(iii): the free write capabilities of a typed process are `dom Π`;
* Lemma 2ₚ(p): pure composition `B ▹ G`;
* Lemma 2(ii): composition `B ▹ P` of a sequential body with a continuation.

The two composition lemmas speak about the *normal exits* of the derivation
of the body. Here an exit is a relation between the entry contexts, the body
and the contexts at one `0` of the body (`PExit`, `Exit`); it follows the
typing rules, so the exits of a derivation are among them.

`▹` is defined on raw syntax (`Syntax.lean`). The side conditions of §1.7 say
when the raw operation is the one of the specification (no capture); the
statements below hold for the raw operation without them, because their
hypothesis is a typing of the continuation at each exit, under that exit's
own context.

`Pi` stands for the linear context `Π` of the specification.
-/
import StreamLog.Weaken

namespace StreamLog

/-! ### Linear contexts -/

/-- An element of the first of two lists of one length has a partner in their zip. -/
theorem List.exists_mem_zip_left {α β : Type} {a : α} :
    ∀ {as : List α} {bs : List β}, a ∈ as → as.length = bs.length → ∃ b, (a, b) ∈ as.zip bs
  | [], _, h, _ => absurd h List.not_mem_nil
  | _ :: _, [], _, hl => by simp at hl
  | a' :: as, b' :: bs, h, hl => by
    rcases List.mem_cons.mp h with e | h
    · exact ⟨b', by rw [e]; exact List.mem_cons_self⟩
    · obtain ⟨b, hb⟩ := List.exists_mem_zip_left h (by simpa using hl)
      exact ⟨b, List.mem_cons_of_mem _ hb⟩

theorem mem_nil_or {α : Type} {a : α} {p : Prop} : (a ∈ ([] : List α) ∨ p) ↔ p :=
  ⟨fun h => h.elim (fun h' => by cases h') id, Or.inr⟩

namespace PCtx

theorem eraseL_of_mem {Pi : PCtx} {ws : List Cap} {v : Cap} (h : v ∈ ws) :
    Pi.eraseL ws v = none := by
  simp [PCtx.eraseL, h]

theorem eraseL_of_not_mem {Pi : PCtx} {ws : List Cap} {v : Cap} (h : v ∉ ws) :
    Pi.eraseL ws v = Pi v := by
  simp [PCtx.eraseL, h]

/-- The capabilities handed to a call, together with what is left, are the
context. -/
theorem mem_or_eraseL {Pi : PCtx} {cs : List (Cap × Ty)}
    (hcs : ∀ w τ, (w, τ) ∈ cs → Pi w = some τ) (v : Cap) :
    (v ∈ cs.map Prod.fst ∨ (Pi.eraseL (cs.map Prod.fst)) v ≠ none) ↔ Pi v ≠ none := by
  constructor
  · rintro (h | h)
    · obtain ⟨p, hp, hpv⟩ := List.mem_map.mp h
      have hp' : Pi p.1 = some p.2 := hcs p.1 p.2 hp
      rw [← hpv, hp']
      exact Option.some_ne_none _
    · intro e
      apply h
      by_cases hv : v ∈ cs.map Prod.fst
      · exact eraseL_of_mem hv
      · rw [eraseL_of_not_mem hv]; exact e
  · intro h
    by_cases hv : v ∈ cs.map Prod.fst
    · exact Or.inl hv
    · refine Or.inr ?_
      rw [eraseL_of_not_mem hv]
      exact h

theorem Split.eq_none {Pi Pi₁ Pi₂ : PCtx} (h : Pi.Split Pi₁ Pi₂) {w : Cap}
    (h₁ : Pi₁ w = none) (h₂ : Pi₂ w = none) : Pi w = none := by
  rcases h w with ⟨_, e⟩ | ⟨_, e⟩
  · rw [← e]; exact h₂
  · rw [← e]; exact h₁

theorem Split.left_some {Pi Pi₁ Pi₂ : PCtx} (h : Pi.Split Pi₁ Pi₂) {w : Cap} {τ : Ty}
    (h₁ : Pi₁ w = some τ) : Pi w = some τ ∧ Pi₂ w = none := by
  rcases h w with ⟨e₁, _⟩ | ⟨e₂, e⟩
  · rw [h₁] at e₁; cases e₁
  · refine ⟨?_, e₂⟩
    rw [← e]; exact h₁

theorem Split.eq_of_left_empty {Pi Pi₁ Pi₂ : PCtx} (h : Pi.Split Pi₁ Pi₂)
    (h₁ : ∀ w, Pi₁ w = none) : Pi = Pi₂ := by
  funext w
  rcases h w with ⟨_, e⟩ | ⟨e₂, e⟩
  · exact e.symm
  · rw [← e, h₁ w, e₂]

theorem Split.erase_left {Pi Pi₁ Pi₂ : PCtx} (h : Pi.Split Pi₁ Pi₂) {w : Cap}
    (hw : Pi₂ w = none) : (Pi.erase w).Split (Pi₁.erase w) Pi₂ := by
  intro v
  by_cases hv : v = w
  · rw [hv]
    refine Or.inl ⟨PCtx.erase_same _ _, ?_⟩
    rw [PCtx.erase_same]; exact hw
  · rw [PCtx.erase_other hv, PCtx.erase_other hv]
    exact h v

theorem Split.eraseL_left {Pi Pi₁ Pi₂ : PCtx} (h : Pi.Split Pi₁ Pi₂) {ws : List Cap}
    (hws : ∀ w, w ∈ ws → Pi₂ w = none) : (Pi.eraseL ws).Split (Pi₁.eraseL ws) Pi₂ := by
  intro v
  by_cases hv : v ∈ ws
  · rw [eraseL_of_mem hv, eraseL_of_mem hv]
    exact Or.inl ⟨rfl, hws v hv⟩
  · rw [eraseL_of_not_mem hv, eraseL_of_not_mem hv]
    exact h v

theorem Split.ins_left {Pi Pi₁ Pi₂ : PCtx} (h : Pi.Split Pi₁ Pi₂) {w : Cap}
    (hw : Pi₂ w = none) (τ : Ty) : (Pi.ins w τ).Split (Pi₁.ins w τ) Pi₂ := by
  intro v
  by_cases hv : v = w
  · rw [hv]
    exact Or.inr ⟨hw, (PCtx.ins_same Pi₁ w τ).trans (PCtx.ins_same Pi w τ).symm⟩
  · rw [PCtx.ins_other τ hv, PCtx.ins_other τ hv]
    exact h v

/-- v0.13: the capabilities a receive binds, put on the left of a split. -/
theorem Split.insL_left {Pi Pi₁ Pi₂ : PCtx} (h : Pi.Split Pi₁ Pi₂) :
    ∀ {L : List (Cap × Ty)}, (∀ p, p ∈ L → Pi₂ p.1 = none) → (Pi.insL L).Split (Pi₁.insL L) Pi₂
  | [], _ => h
  | (w, τ) :: L, hL => by
    show ((Pi.insL L).ins w τ).Split ((Pi₁.insL L).ins w τ) Pi₂
    exact (Split.insL_left h (L := L) (fun p hp => hL p (List.mem_cons_of_mem _ hp))).ins_left
      (hL (w, τ) List.mem_cons_self) τ

theorem insL_of_not_mem {Pi : PCtx} {v : Cap} :
    ∀ {L : List (Cap × Ty)}, v ∉ L.map Prod.fst → Pi.insL L v = Pi v
  | [], _ => rfl
  | (w, τ) :: L, hv => by
    have hvw : v ≠ w := fun e => hv (by rw [e]; exact List.mem_cons_self)
    show (Pi.insL L).ins w τ v = Pi v
    rw [PCtx.ins_other τ hvw]
    exact insL_of_not_mem (fun h => hv (List.mem_cons_of_mem _ h))

theorem insL_of_mem {Pi : PCtx} {v : Cap} :
    ∀ {L : List (Cap × Ty)}, v ∈ L.map Prod.fst → Pi.insL L v ≠ none
  | [], h => absurd h List.not_mem_nil
  | (w, τ) :: L, hv => by
    show (Pi.insL L).ins w τ v ≠ none
    by_cases hvw : v = w
    · rw [hvw, PCtx.ins_same]; exact Option.some_ne_none _
    · rw [PCtx.ins_other τ hvw]
      exact insL_of_mem (List.mem_of_ne_of_mem hvw hv)

end PCtx

/-! ### Free write capabilities, clause by clause -/

namespace Action

theorem caps_send {k t : Term} : (Action.send k t).caps = [] := rfl
theorem caps_recv {k : Term} {x : Var} : (Action.recv k x).caps = [] := rfl
theorem caps_unify {t₁ t₂ : Term} : (Action.unify t₁ t₂).caps = [] := rfl
theorem caps_bind {w : Cap} {t : Term} : (Action.bind w t).caps = [w] := rfl
theorem caps_wait {k : Term} {x : Var} : (Action.wait k x).caps = [] := rfl
theorem caps_call {q : Ref} {es : List Actual} : (Action.call q es).caps = Actual.caps es := rfl
theorem caps_spawn {q : Ref} {es : List Actual} :
    (Action.spawn q es).caps = Actual.caps es := rfl
theorem caps_once {p : PredSym} {ū : List Term} : (Action.once p ū).caps = [] := rfl
theorem caps_all {kd : AllKind} {d t : Term} {p : PredSym} {ū : List Term} :
    (Action.all kd d t p ū).caps = [] := rfl

end Action

namespace Proc

theorem fcaps_nil : Proc.nil.fcaps = [] := rfl
theorem fcaps_newc {c : Name} {τ : Ty} {κ : Nat} {P : Proc} :
    (Proc.newc c τ κ P).fcaps = P.fcaps := rfl
theorem fcaps_ex {x : Var} {τ : Ty} {P : Proc} : (Proc.ex x τ P).fcaps = P.fcaps := rfl

theorem mem_fcaps_act {a : Action} {P : Proc} {w : Cap} :
    w ∈ (Proc.act a P).fcaps ↔ w ∈ a.caps ∨ w ∈ P.fcaps := by
  show w ∈ a.caps ++ P.fcaps ↔ _
  exact List.mem_append

theorem mem_fcaps_ite {p : PredSym} {ū : List Term} {P Q : Proc} {w : Cap} :
    w ∈ (Proc.ite p ū P Q).fcaps ↔ w ∈ P.fcaps ∨ w ∈ Q.fcaps := by
  show w ∈ P.fcaps ++ Q.fcaps ↔ _
  exact List.mem_append

theorem mem_fcaps_par {P Q : Proc} {w : Cap} :
    w ∈ (Proc.par P Q).fcaps ↔ w ∈ P.fcaps ∨ w ∈ Q.fcaps := by
  show w ∈ P.fcaps ++ Q.fcaps ↔ _
  exact List.mem_append

theorem mem_fcaps_newf {φ : Name} {τ : Ty} {P : Proc} {w : Cap} :
    w ∈ (Proc.newf φ τ P).fcaps ↔ w ∈ P.fcaps ∧ w ≠ .fut φ := by
  show w ∈ P.fcaps.filter (fun w => w ≠ .fut φ) ↔ _
  simp [List.mem_filter]

end Proc

/-- For well-formed actuals, the capabilities of the argument list are the
linear part `Π_args` of (proc). -/
theorem PArgs.caps_eq {D : Decls} {Δ : NCtx} {Γ : Ctx} {sig : List ParamTy} {es : List Actual}
    (h : PArgs D Δ Γ sig es) : Actual.caps es = (pCaps sig es).map Prod.fst := by
  induction h with
  | nil => rfl
  | @val m τ sig t es _ _ _ ih =>
    show Actual.caps es = (pCaps sig es).map Prod.fst
    exact ih
  | @prom τ sig w es _ ih =>
    show w :: Actual.caps es = w :: (pCaps sig es).map Prod.fst
    rw [ih]

/-! ### Lemma 2(iii) -/

section FreeCaps

variable {D : Decls} {O : VSet} {Γ : Ctx} {Δ : NCtx} {Pi : PCtx} {P : Proc}

/-- **Lemma 2(iii).** If `O;Γ;Δ;Π ⊢ P`, the free write capabilities of `P`
(`fwc(P)` together with its free promise variables) are exactly `dom Π`.
Capabilities bound by a `(νφ:τ)` inside `P` are not in `Π`. -/
theorem lemma2_iii (h : Typed D O Γ Δ Pi P) : ∀ v, v ∈ P.fcaps ↔ Pi v ≠ none := by
  induction h with
  | nil _ hpi =>
    intro v
    rw [Proc.fcaps_nil]
    exact ⟨fun h => (by cases h), fun h => absurd (hpi v) h⟩
  | send _ _ _ _ _ ih =>
    intro v
    rw [Proc.mem_fcaps_act, Action.caps_send, mem_nil_or]
    exact ih v
  | recv _ _ _ _ _ _ ih =>
    intro v
    rw [Proc.mem_fcaps_act, Action.caps_recv, mem_nil_or]
    exact ih v
  | unify _ _ _ ih =>
    intro v
    rw [Proc.mem_fcaps_act, Action.caps_unify, mem_nil_or]
    exact ih v
  | @bind Γ Δ Pi w t τ P hw _ _ _ ih =>
    intro v
    rw [Proc.mem_fcaps_act, Action.caps_bind, List.mem_singleton, ih v]
    constructor
    · rintro (hv | hv)
      · rw [hv, hw]; exact Option.some_ne_none _
      · intro e
        apply hv
        by_cases hvw : v = w
        · rw [hvw]; exact PCtx.erase_same _ _
        · rw [PCtx.erase_other hvw]; exact e
    · intro hv
      by_cases hvw : v = w
      · exact Or.inl hvw
      · refine Or.inr ?_
        rw [PCtx.erase_other hvw]
        exact hv
  | wait _ _ _ _ _ ih =>
    intro v
    rw [Proc.mem_fcaps_act, Action.caps_wait, mem_nil_or]
    exact ih v
  | @call Γ Δ Pi q sig es P _ ha _ hcaps _ ih =>
    intro v
    rw [Proc.mem_fcaps_act, Action.caps_call, ha.caps_eq, ih v]
    exact PCtx.mem_or_eraseL hcaps v
  | @spawn Γ Δ Pi q sig es P _ _ ha _ hcaps _ ih =>
    intro v
    rw [Proc.mem_fcaps_act, Action.caps_spawn, ha.caps_eq, ih v]
    exact PCtx.mem_or_eraseL hcaps v
  | once _ _ ih =>
    intro v
    rw [Proc.mem_fcaps_act, Action.caps_once, mem_nil_or]
    exact ih v
  | ite _ _ _ ih₁ ih₂ =>
    intro v
    rw [Proc.mem_fcaps_ite, ih₁ v, ih₂ v]
    exact ⟨fun h => h.elim id id, Or.inl⟩
  | all _ _ _ _ _ _ _ ih =>
    intro v
    rw [Proc.mem_fcaps_act, Action.caps_all, mem_nil_or]
    exact ih v
  | par hs _ _ ih₁ ih₂ =>
    intro v
    rw [Proc.mem_fcaps_par, ih₁ v, ih₂ v]
    rcases hs v with ⟨h₁, h₂⟩ | ⟨h₂, h₁⟩
    · rw [h₁, h₂]
      exact ⟨fun h => h.elim (fun h' => absurd rfl h') id, Or.inr⟩
    · rw [h₂, h₁]
      exact ⟨fun h => h.elim id (fun h' => absurd rfl h'), Or.inl⟩
  | newc _ _ ih =>
    intro v
    rw [Proc.fcaps_newc]
    exact ih v
  | @newf Γ Δ Pi φ τ P _ hpi _ ih =>
    intro v
    rw [Proc.mem_fcaps_newf, ih v]
    constructor
    · rintro ⟨hv, hne⟩
      rw [PCtx.ins_other _ hne] at hv
      exact hv
    · intro hv
      have hne : v ≠ .fut φ := fun e => hv (by rw [e]; exact hpi)
      refine ⟨?_, hne⟩
      rw [PCtx.ins_other _ hne]
      exact hv
  | ex _ _ _ ih =>
    intro v
    rw [Proc.fcaps_ex]
    exact ih v
  | @sendc Γ Δ Pi k t τ σs ws P _ _ _ _ _ hlen hcaps _ ih =>
    intro v
    have e : ws = (ws.zip σs).map Prod.fst := (List.map_fst_zip (by omega)).symm
    rw [Proc.mem_fcaps_act, ih v]
    show v ∈ ws ∨ (Pi.eraseL ws) v ≠ none ↔ Pi v ≠ none
    rw [e]
    exact PCtx.mem_or_eraseL hcaps v
  | @recvc Γ Δ Pi k x ys τ σs P _ _ _ _ hys _ _ _ _ ih =>
    intro v
    show v ∈ P.fcaps.filter (fun w => w ∉ ys.map Cap.pvar) ↔ Pi v ≠ none
    rw [List.mem_filter, ih v]
    by_cases hv : v ∈ ys.map Cap.pvar
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
      have hy' : Pi (Cap.pvar y) = none := (hys y hy).2
      simp [hv, hy']
    · have hv' : v ∉ ((ys.map Cap.pvar).zip σs).map Prod.fst := by
        intro h
        obtain ⟨p, hp, e⟩ := List.mem_map.mp h
        rw [← e] at hv
        exact hv (List.of_mem_zip hp).1
      rw [PCtx.insL_of_not_mem hv']
      simp [hv]
  | @on Γ Δ Pi k x ys τ σs P Q _ _ _ _ hys _ _ _ _ _ ih₁ ih₂ =>
    intro v
    show v ∈ P.fcaps.filter (fun w => w ∉ ys.map Cap.pvar) ++ Q.fcaps ↔ Pi v ≠ none
    rw [List.mem_append, List.mem_filter, ih₁ v, ih₂ v]
    by_cases hv : v ∈ ys.map Cap.pvar
    · simp [hv]
    · have hv' : v ∉ ((ys.map Cap.pvar).zip σs).map Prod.fst := by
        intro h
        obtain ⟨p, hp, e⟩ := List.mem_map.mp h
        rw [← e] at hv
        exact hv (List.of_mem_zip hp).1
      rw [PCtx.insL_of_not_mem hv']
      simp [hv]
  | @group Γ Δ Pi w q sig es P _ _ ha _ hcaps _ hpw _ ih =>
    intro v
    rw [Proc.mem_fcaps_act, ih v]
    show v ∈ w :: Actual.caps es ∨ _ ↔ _
    rw [ha.caps_eq]
    have hcs : ∀ w' τ, (w', τ) ∈ (w, Ty.outcome) :: pCaps sig es → Pi w' = some τ := by
      intro w' τ hm
      rcases List.mem_cons.mp hm with e | hm
      · cases e; exact hpw
      · exact hcaps w' τ hm
    exact PCtx.mem_or_eraseL hcs v
  | newce _ _ _ _ _ _ _ ih => exact ih

end FreeCaps

/-! ### Lemma 2ₚ(p): pure composition -/

/-- `PExit D Δ Γ B Γl`: a derivation for the pure goal `B` that starts under
`Γ` reaches the `0` of `B` under `Γl`. A pure goal has one `0`. -/
inductive PExit (D : Decls) (Δ : NCtx) : Ctx → Goal → Ctx → Prop where
  | nil {Γ : Ctx} : PExit D Δ Γ .nil Γ
  | unify {Γ Γl : Ctx} {t₁ t₂ : Term} {B : Goal} :
      PExit D Δ (Γ.markEq t₁ t₂) B Γl → PExit D Δ Γ (.unify t₁ t₂ B) Γl
  | call {Γ Γ₁ Γl : Ctx} {p : PredSym} {ū : List Term} {B : Goal} :
      Query D Δ Γ p ū Γ₁ → PExit D Δ Γ₁ B Γl → PExit D Δ Γ (.call p ū B) Γl
  | ex {Γ Γl : Ctx} {x : Var} {τ : Ty} {B : Goal} :
      PExit D Δ (Γ.ext x τ .u) B Γl → PExit D Δ Γ (.ex x τ B) Γl
  | neg {Γ Γl : Ctx} {p : PredSym} {ū : List Term} {B : Goal} :
      PExit D Δ Γ B Γl → PExit D Δ Γ (.neg p ū B) Γl
  | agg {Γ Γl : Ctx} {k : AggKind} {d : Term} {zs : List (Var × Ty)} {p : PredSym}
      {ū : List Term} {B : Goal} :
      PExit D Δ (Γ.mark d.vars) B Γl → PExit D Δ Γ (.agg k d zs p ū B) Γl

section PureComposition

variable {D : Decls} {Δ : NCtx} {OB : VSet} {Γ : Ctx} {B G : Goal}

/-- Lemma 2ₚ(p) with what the derivation of `B` provides at its exit made
explicit: the continuation may assume that the obligation `O_B` of the body
is ground there ("it is discharged at the exits of `B`, which is what makes
the exit contexts ground enough for `G`"). -/
theorem lemma2p_p_strong (hB : PTyped D Δ OB Γ B) :
    ∀ {OG : VSet},
      (∀ Γl, PExit D Δ Γ B Γl → (∀ x, OB x → Γl.isG x = true) → PTyped D Δ OG Γl G) →
      PTyped D Δ OG Γ (B ▹ₚ G) := by
  induction hB with
  | nil ho =>
    intro OG hexit
    exact hexit _ .nil ho
  | unify h₁ h₂ _ ih =>
    intro OG hexit
    exact .unify h₁ h₂ (ih (fun Γl hl hg => hexit Γl (.unify hl) hg))
  | call hq _ ih =>
    intro OG hexit
    exact .call hq (ih (fun Γl hl hg => hexit Γl (.call hq hl) hg))
  | @ex O Γ x τ B hx _ ih =>
    intro OG hexit
    refine .ex hx (ih (fun Γl hl hg => ?_))
    have h₁ : PTyped D Δ OG Γl G := hexit Γl (.ex hl) (fun y hy => hg y (Or.inl hy))
    have hx' : Γl.isG x = true := hg x (Or.inr rfl)
    exact lemma2p_o h₁ (X := fun y => y = x) (fun y (hy : y = x) => by rw [hy]; exact hx')
  | neg hq hgr _ ih =>
    intro OG hexit
    exact .neg hq hgr (ih (fun Γl hl hg => hexit Γl (.neg hl) hg))
  | agg hz hnd hq hgr hgz hres hd _ ih =>
    intro OG hexit
    exact .agg hz hnd hq hgr hgz hres hd (ih (fun Γl hl hg => hexit Γl (.agg hl) hg))

/-- **Lemma 2ₚ(p) (pure composition).** Let `O_B;Γ;Δ ⊢ₚ B`. If
`O_G;Γ_l;Δ ⊢ₚ G` at the exit of `B`, then `O_G;Γ;Δ ⊢ₚ B ▹ G`. The obligation
`O_B` of the body does not appear in the conclusion. -/
theorem lemma2p_p {OG : VSet} (hB : PTyped D Δ OB Γ B)
    (hexit : ∀ Γl, PExit D Δ Γ B Γl → PTyped D Δ OG Γl G) : PTyped D Δ OG Γ (B ▹ₚ G) :=
  lemma2p_p_strong hB (fun Γl hl _ => hexit Γl hl)

end PureComposition

/-! ### Lemma 2(ii): composition -/

/-- `Exit D Γ Δ B Γl Δl`: a derivation for the body `B` that starts under
`Γ;Δ` reaches one of the `0`s of `B` under `Γl;Δl`. One constructor per
typing rule, two for (if); there is none for `|`. -/
inductive Exit (D : Decls) : Ctx → NCtx → Proc → Ctx → NCtx → Prop where
  | nil {Γ : Ctx} {Δ : NCtx} : Exit D Γ Δ .nil Γ Δ
  | send {Γ Γl : Ctx} {Δ Δl : NCtx} {k t : Term} {P : Proc} :
      Exit D Γ Δ P Γl Δl → Exit D Γ Δ (.act (.send k t) P) Γl Δl
  | recv {Γ Γl : Ctx} {Δ Δl : NCtx} {k : Term} {x : Var} {τ : Ty} {P : Proc} :
      HasTy D Δ Γ k (.ch τ) → Exit D (Γ.ext x τ .g) Δ P Γl Δl →
      Exit D Γ Δ (.act (.recv k x) P) Γl Δl
  | unify {Γ Γl : Ctx} {Δ Δl : NCtx} {t₁ t₂ : Term} {P : Proc} :
      Exit D (Γ.markEq t₁ t₂) Δ P Γl Δl → Exit D Γ Δ (.act (.unify t₁ t₂) P) Γl Δl
  | bind {Γ Γl : Ctx} {Δ Δl : NCtx} {w : Cap} {t : Term} {P : Proc} :
      Exit D Γ Δ P Γl Δl → Exit D Γ Δ (.act (.bind w t) P) Γl Δl
  | wait {Γ Γl : Ctx} {Δ Δl : NCtx} {k : Term} {x : Var} {τ : Ty} {P : Proc} :
      HasTy D Δ Γ k (.fut τ) → Exit D (Γ.ext x τ .g) Δ P Γl Δl →
      Exit D Γ Δ (.act (.wait k x) P) Γl Δl
  | call {Γ Γl : Ctx} {Δ Δl : NCtx} {q : Ref} {sig : List ParamTy} {es : List Actual}
      {P : Proc} :
      D.HasProcSig q sig → Exit D (Γ.mark (Term.varsL (pOuts sig es))) Δ P Γl Δl →
      Exit D Γ Δ (.act (.call q es) P) Γl Δl
  | spawn {Γ Γl : Ctx} {Δ Δl : NCtx} {q : Ref} {es : List Actual} {P : Proc} :
      Exit D Γ Δ P Γl Δl → Exit D Γ Δ (.act (.spawn q es) P) Γl Δl
  | once {Γ Γ₁ Γl : Ctx} {Δ Δl : NCtx} {p : PredSym} {ū : List Term} {P : Proc} :
      Query D Δ Γ p ū Γ₁ → Exit D Γ₁ Δ P Γl Δl → Exit D Γ Δ (.act (.once p ū) P) Γl Δl
  | iteThen {Γ Γ₁ Γl : Ctx} {Δ Δl : NCtx} {p : PredSym} {ū : List Term} {P₁ P₂ : Proc} :
      Query D Δ Γ p ū Γ₁ → Exit D Γ₁ Δ P₁ Γl Δl → Exit D Γ Δ (.ite p ū P₁ P₂) Γl Δl
  | iteElse {Γ Γl : Ctx} {Δ Δl : NCtx} {p : PredSym} {ū : List Term} {P₁ P₂ : Proc} :
      Exit D Γ Δ P₂ Γl Δl → Exit D Γ Δ (.ite p ū P₁ P₂) Γl Δl
  | all {Γ Γl : Ctx} {Δ Δl : NCtx} {kd : AllKind} {d t : Term} {p : PredSym}
      {ū : List Term} {P : Proc} :
      Exit D (Γ.mark d.vars) Δ P Γl Δl → Exit D Γ Δ (.act (.all kd d t p ū) P) Γl Δl
  | newc {Γ Γl : Ctx} {Δ Δl : NCtx} {c : Name} {τ : Ty} {κ : Nat} {P : Proc} :
      Exit D Γ (Δ.ext c (.ch τ)) P Γl Δl → Exit D Γ Δ (.newc c τ κ P) Γl Δl
  | newf {Γ Γl : Ctx} {Δ Δl : NCtx} {φ : Name} {τ : Ty} {P : Proc} :
      Exit D Γ (Δ.ext φ (.fut τ)) P Γl Δl → Exit D Γ Δ (.newf φ τ P) Γl Δl
  | ex {Γ Γl : Ctx} {Δ Δl : NCtx} {x : Var} {τ : Ty} {P : Proc} :
      Exit D (Γ.ext x τ .u) Δ P Γl Δl → Exit D Γ Δ (.ex x τ P) Γl Δl
  | sendc {Γ Γl : Ctx} {Δ Δl : NCtx} {k t : Term} {ws : List Cap} {P : Proc} :
      Exit D Γ Δ P Γl Δl → Exit D Γ Δ (.act (.sendc k t ws) P) Γl Δl
  | recvc {Γ Γl : Ctx} {Δ Δl : NCtx} {k : Term} {x : Var} {ys : List Var} {τ : Ty}
      {σs : List Ty} {P : Proc} :
      (HasTy D Δ Γ k (.ch (τ.msgOf σs)) ∨ HasTy D Δ Γ k (.rcv (τ.msgOf σs))) →
      Exit D (Γ.ext x τ .g) Δ P Γl Δl → Exit D Γ Δ (.recvc k x ys P) Γl Δl
  | onThen {Γ Γl : Ctx} {Δ Δl : NCtx} {k : Term} {x : Var} {ys : List Var} {τ : Ty}
      {σs : List Ty} {P Q : Proc} :
      (HasTy D Δ Γ k (.ch (τ.msgOf σs)) ∨ HasTy D Δ Γ k (.rcv (τ.msgOf σs))) →
      Exit D (Γ.ext x τ .g) Δ P Γl Δl → Exit D Γ Δ (.on k x ys P Q) Γl Δl
  | onElse {Γ Γl : Ctx} {Δ Δl : NCtx} {k : Term} {x : Var} {ys : List Var} {P Q : Proc} :
      Exit D Γ Δ Q Γl Δl → Exit D Γ Δ (.on k x ys P Q) Γl Δl
  | group {Γ Γl : Ctx} {Δ Δl : NCtx} {w : Cap} {q : Ref} {es : List Actual} {P : Proc} :
      Exit D Γ Δ P Γl Δl → Exit D Γ Δ (.act (.group w q es) P) Γl Δl
  | newce {Γ Γl : Ctx} {Δ Δl : NCtx} {c cp cm : Name} {μ : Ty} {κ : Nat} {P : Proc} :
      Exit D Γ (((Δ.ext c (.ch μ)).ext cp (.snd μ)).ext cm (.rcv μ)) P Γl Δl →
      Exit D Γ Δ (.newce c cp cm μ κ P) Γl Δl

section Composition

variable {D : Decls} {O OP : VSet} {Γ : Ctx} {Δ : NCtx} {PiB PiP : PCtx} {B P : Proc}

/-- Lemma 2(ii) with what the derivation of `B` provides at its exits made
explicit: at each exit the continuation may assume that the obligation of the
body is ground (this is how Lemma 4(iv) uses it: the outputs of the call are
ground at every exit of the instantiated body).

`Pi.Split PiB PiP` is `Π = Π_B, Π_P` with `dom Π_B ∩ dom Π_P = ∅`. The two
freshness hypotheses are the conditions "`pv(Π_P)` is disjoint from the
variables bound in `B`" and the §1.7 condition on the names bound in `B`, as
far as the linear context is concerned. -/
theorem lemma2_ii_strong (hB : Typed D O Γ Δ PiB B) :
    ∀ {Pi : PCtx}, B.Seq → Pi.Split PiB PiP →
      (∀ x, x ∈ B.bv → PiP (.pvar x) = none) →
      (∀ φ, φ ∈ B.bn → PiP (.fut φ) = none) →
      (∀ Γl Δl, Exit D Γ Δ B Γl Δl → (∀ x, O x → Γl.isG x = true) →
        Typed D OP Γl Δl PiP P) →
      Typed D OP Γ Δ Pi (B ▹ P) := by
  induction hB with
  | nil ho hpi =>
    intro Pi _ hsplit _ _ hexit
    rw [hsplit.eq_of_left_empty hpi]
    exact hexit _ _ .nil ho
  | send hk gk ht gt _ ih =>
    intro Pi hseq hsplit hbv hbn hexit
    exact .send hk gk ht gt
      (ih hseq hsplit (fun x hx => hbv x (Proc.mem_bv_act hx))
        (fun c hc => hbn c (Proc.mem_bn_act hc))
        (fun Γl Δl hl hg => hexit Γl Δl (.send hl) hg))
  | @recv Γ Δ PiB k x τ B hk gk hx hpi hτm _ ih =>
    intro Pi hseq hsplit hbv hbn hexit
    have hpi' : Pi (.pvar x) = none := hsplit.eq_none hpi (hbv x Proc.mem_bv_recv)
    exact .recv hk gk hx hpi' hτm
      (ih hseq hsplit (fun y hy => hbv y (Proc.mem_bv_act hy))
        (fun c hc => hbn c (Proc.mem_bn_act hc))
        (fun Γl Δl hl hg => hexit Γl Δl (.recv hk hl) hg))
  | unify h₁ h₂ _ ih =>
    intro Pi hseq hsplit hbv hbn hexit
    exact .unify h₁ h₂
      (ih hseq hsplit (fun x hx => hbv x (Proc.mem_bv_act hx))
        (fun c hc => hbn c (Proc.mem_bn_act hc))
        (fun Γl Δl hl hg => hexit Γl Δl (.unify hl) hg))
  | @bind Γ Δ PiB w t τ B hw ht gt _ ih =>
    intro Pi hseq hsplit hbv hbn hexit
    have hw' := hsplit.left_some hw
    exact .bind hw'.1 ht gt
      (ih hseq (hsplit.erase_left hw'.2) (fun x hx => hbv x (Proc.mem_bv_act hx))
        (fun c hc => hbn c (Proc.mem_bn_act hc))
        (fun Γl Δl hl hg => hexit Γl Δl (.bind hl) hg))
  | @wait Γ Δ PiB k x τ B hk gk hx hpi _ ih =>
    intro Pi hseq hsplit hbv hbn hexit
    have hpi' : Pi (.pvar x) = none := hsplit.eq_none hpi (hbv x Proc.mem_bv_wait)
    exact .wait hk gk hx hpi'
      (ih hseq hsplit (fun y hy => hbv y (Proc.mem_bv_act hy))
        (fun c hc => hbn c (Proc.mem_bn_act hc))
        (fun Γl Δl hl hg => hexit Γl Δl (.wait hk hl) hg))
  | @call Γ Δ PiB q sig es B hs ha hnd hcaps _ ih =>
    intro Pi hseq hsplit hbv hbn hexit
    have hcaps' : ∀ w τ, (w, τ) ∈ pCaps sig es → Pi w = some τ :=
      fun w τ hw => (hsplit.left_some (hcaps w τ hw)).1
    have hfree : ∀ w, w ∈ (pCaps sig es).map Prod.fst → PiP w = none := by
      intro w hw
      obtain ⟨p, hp, hpw⟩ := List.mem_map.mp hw
      have hp' : PiB p.1 = some p.2 := hcaps p.1 p.2 hp
      rw [← hpw]
      exact (hsplit.left_some hp').2
    exact .call hs ha hnd hcaps'
      (ih hseq (hsplit.eraseL_left hfree) (fun x hx => hbv x (Proc.mem_bv_act hx))
        (fun c hc => hbn c (Proc.mem_bn_act hc))
        (fun Γl Δl hl hg => hexit Γl Δl (.call hs hl) hg))
  | @spawn Γ Δ PiB q sig es B hs hai ha hnd hcaps _ ih =>
    intro Pi hseq hsplit hbv hbn hexit
    have hcaps' : ∀ w τ, (w, τ) ∈ pCaps sig es → Pi w = some τ :=
      fun w τ hw => (hsplit.left_some (hcaps w τ hw)).1
    have hfree : ∀ w, w ∈ (pCaps sig es).map Prod.fst → PiP w = none := by
      intro w hw
      obtain ⟨p, hp, hpw⟩ := List.mem_map.mp hw
      have hp' : PiB p.1 = some p.2 := hcaps p.1 p.2 hp
      rw [← hpw]
      exact (hsplit.left_some hp').2
    exact .spawn hs hai ha hnd hcaps'
      (ih hseq (hsplit.eraseL_left hfree) (fun x hx => hbv x (Proc.mem_bv_act hx))
        (fun c hc => hbn c (Proc.mem_bn_act hc))
        (fun Γl Δl hl hg => hexit Γl Δl (.spawn hl) hg))
  | once hq _ ih =>
    intro Pi hseq hsplit hbv hbn hexit
    exact .once hq
      (ih hseq hsplit (fun x hx => hbv x (Proc.mem_bv_act hx))
        (fun c hc => hbn c (Proc.mem_bn_act hc))
        (fun Γl Δl hl hg => hexit Γl Δl (.once hq hl) hg))
  | @ite Γ Γ₁ Δ PiB p ū B₁ B₂ hq _ _ ih₁ ih₂ =>
    intro Pi hseq hsplit hbv hbn hexit
    have hseq' : B₁.Seq ∧ B₂.Seq := hseq
    exact .ite hq
      (ih₁ hseq'.1 hsplit (fun x hx => hbv x (Proc.mem_bv_ite_left hx))
        (fun c hc => hbn c (Proc.mem_bn_ite_left hc))
        (fun Γl Δl hl hg => hexit Γl Δl (.iteThen hq hl) hg))
      (ih₂ hseq'.2 hsplit (fun x hx => hbv x (Proc.mem_bv_ite_right hx))
        (fun c hc => hbn c (Proc.mem_bn_ite_right hc))
        (fun Γl Δl hl hg => hexit Γl Δl (.iteElse hl) hg))
  | all hq ht gt hd hnf hgpu _ ih =>
    intro Pi hseq hsplit hbv hbn hexit
    exact .all hq ht gt hd hnf hgpu
      (ih hseq hsplit (fun x hx => hbv x (Proc.mem_bv_act hx))
        (fun c hc => hbn c (Proc.mem_bn_act hc))
        (fun Γl Δl hl hg => hexit Γl Δl (.all hl) hg))
  | par _ _ _ _ _ =>
    intro Pi hseq
    exact False.elim hseq
  | newc hc _ ih =>
    intro Pi hseq hsplit hbv hbn hexit
    exact .newc hc
      (ih hseq hsplit (fun x hx => hbv x (Proc.mem_bv_newc hx))
        (fun c' hc' => hbn c' (Proc.mem_bn_newc hc'))
        (fun Γl Δl hl hg => hexit Γl Δl (.newc hl) hg))
  | @newf Γ Δ PiB φ τ B hφ hpi _ ih =>
    intro Pi hseq hsplit hbv hbn hexit
    have hφP : PiP (.fut φ) = none := hbn φ Proc.mem_bn_newf_self
    have hpi' : Pi (.fut φ) = none := hsplit.eq_none hpi hφP
    exact .newf hφ hpi'
      (ih hseq (hsplit.ins_left hφP τ) (fun x hx => hbv x (Proc.mem_bv_newf hx))
        (fun c' hc' => hbn c' (Proc.mem_bn_newf hc'))
        (fun Γl Δl hl hg => hexit Γl Δl (.newf hl) hg))
  | @ex Γ Δ PiB x τ B hx hpi _ ih =>
    intro Pi hseq hsplit hbv hbn hexit
    have hpi' : Pi (.pvar x) = none := hsplit.eq_none hpi (hbv x Proc.mem_bv_ex_self)
    exact .ex hx hpi'
      (ih hseq hsplit (fun y hy => hbv y (Proc.mem_bv_ex hy))
        (fun c hc => hbn c (Proc.mem_bn_ex hc))
        (fun Γl Δl hl hg => hexit Γl Δl (.ex hl) hg))
  | @sendc Γ Δ PiB k t τ σs ws B hk gk ht gt hnd hlen hcaps _ ih =>
    intro Pi hseq hsplit hbv hbn hexit
    have hcaps' : ∀ w σ, (w, σ) ∈ ws.zip σs → Pi w = some σ :=
      fun w σ hw => (hsplit.left_some (hcaps w σ hw)).1
    have hfree : ∀ w, w ∈ ws → PiP w = none := by
      intro w hw
      obtain ⟨σ, hσ⟩ := List.exists_mem_zip_left hw hlen
      exact (hsplit.left_some (hcaps w σ hσ)).2
    exact .sendc hk gk ht gt hnd hlen hcaps'
      (ih hseq (hsplit.eraseL_left hfree) (fun x hx => hbv x (Proc.mem_bv_act hx))
        (fun c hc => hbn c (Proc.mem_bn_act hc))
        (fun Γl Δl hl hg => hexit Γl Δl (.sendc hl) hg))
  | @recvc Γ Δ PiB k x ys τ σs B hk gk hx hpi hys hnd hlen hτm _ ih =>
    intro Pi hseq hsplit hbv hbn hexit
    have hpi' : Pi (.pvar x) = none := hsplit.eq_none hpi (hbv x List.mem_cons_self)
    have hys' : ∀ y, y ∈ ys → Γ y = none ∧ Pi (.pvar y) = none := fun y hy =>
      ⟨(hys y hy).1, hsplit.eq_none (hys y hy).2
        (hbv y (List.mem_cons_of_mem _ (List.mem_append_left _ hy)))⟩
    have hL : ∀ p, p ∈ (ys.map Cap.pvar).zip σs → PiP p.1 = none := by
      intro p hp
      obtain ⟨y, hy, e⟩ := List.mem_map.mp (List.of_mem_zip hp).1
      rw [← e]
      exact hbv y (List.mem_cons_of_mem _ (List.mem_append_left _ hy))
    exact .recvc hk gk hx hpi' hys' hnd hlen hτm
      (ih hseq (hsplit.insL_left hL)
        (fun y hy => hbv y (List.mem_cons_of_mem _ (List.mem_append_right _ hy)))
        (fun c hc => hbn c hc)
        (fun Γl Δl hl hg => hexit Γl Δl (.recvc hk hl) hg))
  | @on Γ Δ PiB k x ys τ σs B₁ B₂ hk gk hx hpi hys hnd hlen hτm _ _ ih₁ ih₂ =>
    intro Pi hseq hsplit hbv hbn hexit
    have hseq' : B₁.Seq ∧ B₂.Seq := hseq
    have hpi' : Pi (.pvar x) = none := hsplit.eq_none hpi (hbv x List.mem_cons_self)
    have hys' : ∀ y, y ∈ ys → Γ y = none ∧ Pi (.pvar y) = none := fun y hy =>
      ⟨(hys y hy).1, hsplit.eq_none (hys y hy).2
        (hbv y (List.mem_cons_of_mem _ (List.mem_append_left _ hy)))⟩
    have hL : ∀ p, p ∈ (ys.map Cap.pvar).zip σs → PiP p.1 = none := by
      intro p hp
      obtain ⟨y, hy, e⟩ := List.mem_map.mp (List.of_mem_zip hp).1
      rw [← e]
      exact hbv y (List.mem_cons_of_mem _ (List.mem_append_left _ hy))
    exact .on hk gk hx hpi' hys' hnd hlen hτm
      (ih₁ hseq'.1 (hsplit.insL_left hL)
        (fun y hy => hbv y (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_append_left _ hy))))
        (fun c hc => hbn c (List.mem_append_left _ hc))
        (fun Γl Δl hl hg => hexit Γl Δl (.onThen hk hl) hg))
      (ih₂ hseq'.2 hsplit
        (fun y hy => hbv y (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_append_right _ hy))))
        (fun c hc => hbn c (List.mem_append_right _ hc))
        (fun Γl Δl hl hg => hexit Γl Δl (.onElse hl) hg))
  | @group Γ Δ PiB w q sig es B hs hai ha hnd hcaps hw hpw _ ih =>
    intro Pi hseq hsplit hbv hbn hexit
    have hcaps' : ∀ w' τ, (w', τ) ∈ pCaps sig es → Pi w' = some τ :=
      fun w' τ hw' => (hsplit.left_some (hcaps w' τ hw')).1
    have hfree : ∀ w', w' ∈ w :: (pCaps sig es).map Prod.fst → PiP w' = none := by
      intro w' hw'
      rcases List.mem_cons.mp hw' with e | hw'
      · rw [e]; exact (hsplit.left_some hpw).2
      · obtain ⟨p, hp, hpw'⟩ := List.mem_map.mp hw'
        rw [← hpw']
        exact (hsplit.left_some (hcaps p.1 p.2 hp)).2
    exact .group hs hai ha hnd hcaps' hw (hsplit.left_some hpw).1
      (ih hseq (hsplit.eraseL_left hfree) (fun x hx => hbv x (Proc.mem_bv_act hx))
        (fun c hc => hbn c (Proc.mem_bn_act hc))
        (fun Γl Δl hl hg => hexit Γl Δl (.group hl) hg))
  | newce hc hcp hcm h₁ h₂ h₃ _ ih =>
    intro Pi hseq hsplit hbv hbn hexit
    exact .newce hc hcp hcm h₁ h₂ h₃
      (ih hseq hsplit (fun x hx => hbv x hx)
        (fun c' hc' => hbn c' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ hc'))))
        (fun Γl Δl hl hg => hexit Γl Δl (.newce hl) hg))

/-- **Lemma 2(ii) (Composition).** Let `B` be a sequential body with a
derivation of `O;Γ;Δ;Π_B ⊢ B`, let `dom Π_B ∩ dom Π_P = ∅`, and let `P` be
typable at every normal exit: `O_P;Γ_l;Δ_l;Π_P ⊢ P` for every `l`. Then
`O_P;Γ;Δ;Π_B, Π_P ⊢ B ▹ P`. -/
theorem lemma2_ii {Pi : PCtx} (hB : Typed D O Γ Δ PiB B) (hseq : B.Seq)
    (hsplit : Pi.Split PiB PiP)
    (hbv : ∀ x, x ∈ B.bv → PiP (.pvar x) = none)
    (hbn : ∀ φ, φ ∈ B.bn → PiP (.fut φ) = none)
    (hexit : ∀ Γl Δl, Exit D Γ Δ B Γl Δl → Typed D OP Γl Δl PiP P) :
    Typed D OP Γ Δ Pi (B ▹ P) :=
  lemma2_ii_strong hB hseq hsplit hbv hbn (fun Γl Δl hl _ => hexit Γl Δl hl)

end Composition

end StreamLog
