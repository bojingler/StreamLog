/-
StreamLog v0.10.1, §4.2: structural lemmas about the typing judgments.

* the binders of a typed process are fresh for its contexts (§2.1);
* Lemma 4(ii), monotonicity and weakening, for `Γ` and for `Δ`;
* Lemma 2ₚ(o), obligations may be extended by ground variables;
* Lemma 9, canonical forms.

`Pi` stands for the linear context `Π` of the specification.
-/
import StreamLog.Facts

namespace StreamLog

/-! ### Binders, clause by clause -/

namespace Proc

theorem bv_nil : Proc.nil.bv = [] := rfl
theorem bv_send {k t : Term} {P : Proc} : (Proc.act (.send k t) P).bv = P.bv := rfl
theorem bv_recv {k : Term} {x : Var} {P : Proc} :
    (Proc.act (.recv k x) P).bv = x :: P.bv := rfl
theorem bv_unify {t₁ t₂ : Term} {P : Proc} : (Proc.act (.unify t₁ t₂) P).bv = P.bv := rfl
theorem bv_bind {w : Cap} {t : Term} {P : Proc} : (Proc.act (.bind w t) P).bv = P.bv := rfl
theorem bv_wait {k : Term} {x : Var} {P : Proc} :
    (Proc.act (.wait k x) P).bv = x :: P.bv := rfl
theorem bv_call {q : Ref} {es : List Actual} {P : Proc} :
    (Proc.act (.call q es) P).bv = P.bv := rfl
theorem bv_spawn {q : Ref} {es : List Actual} {P : Proc} :
    (Proc.act (.spawn q es) P).bv = P.bv := rfl
theorem bv_once {p : PredSym} {ū : List Term} {P : Proc} :
    (Proc.act (.once p ū) P).bv = P.bv := rfl
theorem bv_all {kd : AllKind} {d t : Term} {p : PredSym} {ū : List Term} {P : Proc} :
    (Proc.act (.all kd d t p ū) P).bv = P.bv := rfl
theorem bv_ite {p : PredSym} {ū : List Term} {P Q : Proc} :
    (Proc.ite p ū P Q).bv = P.bv ++ Q.bv := rfl
theorem bv_par {P Q : Proc} : (Proc.par P Q).bv = P.bv ++ Q.bv := rfl
theorem bv_newc {c : Name} {τ : Ty} {κ : Nat} {P : Proc} : (Proc.newc c τ κ P).bv = P.bv := rfl
theorem bv_newf {φ : Name} {τ : Ty} {P : Proc} : (Proc.newf φ τ P).bv = P.bv := rfl
theorem bv_ex {x : Var} {τ : Ty} {P : Proc} : (Proc.ex x τ P).bv = x :: P.bv := rfl

theorem bn_nil : Proc.nil.bn = [] := rfl
theorem bn_act {a : Action} {P : Proc} : (Proc.act a P).bn = P.bn := rfl
theorem bn_ite {p : PredSym} {ū : List Term} {P Q : Proc} :
    (Proc.ite p ū P Q).bn = P.bn ++ Q.bn := rfl
theorem bn_par {P Q : Proc} : (Proc.par P Q).bn = P.bn ++ Q.bn := rfl
theorem bn_newc {c : Name} {τ : Ty} {κ : Nat} {P : Proc} :
    (Proc.newc c τ κ P).bn = c :: P.bn := rfl
theorem bn_newf {φ : Name} {τ : Ty} {P : Proc} : (Proc.newf φ τ P).bn = φ :: P.bn := rfl
theorem bn_ex {x : Var} {τ : Ty} {P : Proc} : (Proc.ex x τ P).bn = P.bn := rfl

/-- A binder of the continuation is a binder of the prefixed process. -/
theorem mem_bv_act {a : Action} {P : Proc} {x : Var} (h : x ∈ P.bv) :
    x ∈ (Proc.act a P).bv := by
  cases a with
  | send k t => rw [bv_send]; exact h
  | recv k y => rw [bv_recv]; exact List.mem_cons.mpr (Or.inr h)
  | unify t₁ t₂ => rw [bv_unify]; exact h
  | bind w t => rw [bv_bind]; exact h
  | wait k y => rw [bv_wait]; exact List.mem_cons.mpr (Or.inr h)
  | call q es => rw [bv_call]; exact h
  | spawn q es => rw [bv_spawn]; exact h
  | once p ū => rw [bv_once]; exact h
  | all kd d t p ū => rw [bv_all]; exact h
  | sendc k t ws => exact h
  | group w q es => exact h

theorem mem_bv_recv {k : Term} {x : Var} {P : Proc} : x ∈ (Proc.act (.recv k x) P).bv := by
  rw [bv_recv]; exact List.mem_cons.mpr (Or.inl rfl)

theorem mem_bv_wait {k : Term} {x : Var} {P : Proc} : x ∈ (Proc.act (.wait k x) P).bv := by
  rw [bv_wait]; exact List.mem_cons.mpr (Or.inl rfl)

theorem mem_bv_ex_self {x : Var} {τ : Ty} {P : Proc} : x ∈ (Proc.ex x τ P).bv := by
  rw [bv_ex]; exact List.mem_cons.mpr (Or.inl rfl)

theorem mem_bv_ex {x y : Var} {τ : Ty} {P : Proc} (h : y ∈ P.bv) : y ∈ (Proc.ex x τ P).bv := by
  rw [bv_ex]; exact List.mem_cons.mpr (Or.inr h)

theorem mem_bv_ite_left {p : PredSym} {ū : List Term} {P Q : Proc} {x : Var} (h : x ∈ P.bv) :
    x ∈ (Proc.ite p ū P Q).bv := by
  rw [bv_ite]; exact List.mem_append.mpr (Or.inl h)

theorem mem_bv_ite_right {p : PredSym} {ū : List Term} {P Q : Proc} {x : Var} (h : x ∈ Q.bv) :
    x ∈ (Proc.ite p ū P Q).bv := by
  rw [bv_ite]; exact List.mem_append.mpr (Or.inr h)

theorem mem_bv_par_left {P Q : Proc} {x : Var} (h : x ∈ P.bv) : x ∈ (Proc.par P Q).bv := by
  rw [bv_par]; exact List.mem_append.mpr (Or.inl h)

theorem mem_bv_par_right {P Q : Proc} {x : Var} (h : x ∈ Q.bv) : x ∈ (Proc.par P Q).bv := by
  rw [bv_par]; exact List.mem_append.mpr (Or.inr h)

theorem mem_bv_newc {c : Name} {τ : Ty} {κ : Nat} {P : Proc} {x : Var} (h : x ∈ P.bv) :
    x ∈ (Proc.newc c τ κ P).bv := by
  rw [bv_newc]; exact h

theorem mem_bv_newf {φ : Name} {τ : Ty} {P : Proc} {x : Var} (h : x ∈ P.bv) :
    x ∈ (Proc.newf φ τ P).bv := by
  rw [bv_newf]; exact h

theorem mem_bn_act {a : Action} {P : Proc} {c : Name} (h : c ∈ P.bn) :
    c ∈ (Proc.act a P).bn := by
  rw [bn_act]; exact h

theorem mem_bn_ite_left {p : PredSym} {ū : List Term} {P Q : Proc} {c : Name} (h : c ∈ P.bn) :
    c ∈ (Proc.ite p ū P Q).bn := by
  rw [bn_ite]; exact List.mem_append.mpr (Or.inl h)

theorem mem_bn_ite_right {p : PredSym} {ū : List Term} {P Q : Proc} {c : Name} (h : c ∈ Q.bn) :
    c ∈ (Proc.ite p ū P Q).bn := by
  rw [bn_ite]; exact List.mem_append.mpr (Or.inr h)

theorem mem_bn_par_left {P Q : Proc} {c : Name} (h : c ∈ P.bn) : c ∈ (Proc.par P Q).bn := by
  rw [bn_par]; exact List.mem_append.mpr (Or.inl h)

theorem mem_bn_par_right {P Q : Proc} {c : Name} (h : c ∈ Q.bn) : c ∈ (Proc.par P Q).bn := by
  rw [bn_par]; exact List.mem_append.mpr (Or.inr h)

theorem mem_bn_newc_self {c : Name} {τ : Ty} {κ : Nat} {P : Proc} :
    c ∈ (Proc.newc c τ κ P).bn := by
  rw [bn_newc]; exact List.mem_cons.mpr (Or.inl rfl)

theorem mem_bn_newc {c c' : Name} {τ : Ty} {κ : Nat} {P : Proc} (h : c' ∈ P.bn) :
    c' ∈ (Proc.newc c τ κ P).bn := by
  rw [bn_newc]; exact List.mem_cons.mpr (Or.inr h)

theorem mem_bn_newf_self {φ : Name} {τ : Ty} {P : Proc} : φ ∈ (Proc.newf φ τ P).bn := by
  rw [bn_newf]; exact List.mem_cons.mpr (Or.inl rfl)

theorem mem_bn_newf {φ c' : Name} {τ : Ty} {P : Proc} (h : c' ∈ P.bn) :
    c' ∈ (Proc.newf φ τ P).bn := by
  rw [bn_newf]; exact List.mem_cons.mpr (Or.inr h)

theorem mem_bn_ex {x : Var} {τ : Ty} {P : Proc} {c : Name} (h : c ∈ P.bn) :
    c ∈ (Proc.ex x τ P).bn := by
  rw [bn_ex]; exact h

end Proc

namespace Goal

theorem bv_nil : Goal.nil.bv = [] := rfl
theorem bv_unify {t₁ t₂ : Term} {G : Goal} : (Goal.unify t₁ t₂ G).bv = G.bv := rfl
theorem bv_call {p : PredSym} {ū : List Term} {G : Goal} : (Goal.call p ū G).bv = G.bv := rfl
theorem bv_ex {x : Var} {τ : Ty} {G : Goal} : (Goal.ex x τ G).bv = x :: G.bv := rfl

theorem mem_bv_unify {t₁ t₂ : Term} {G : Goal} {x : Var} (h : x ∈ G.bv) :
    x ∈ (Goal.unify t₁ t₂ G).bv := by
  rw [bv_unify]; exact h

theorem mem_bv_call {p : PredSym} {ū : List Term} {G : Goal} {x : Var} (h : x ∈ G.bv) :
    x ∈ (Goal.call p ū G).bv := by
  rw [bv_call]; exact h

theorem mem_bv_ex_self {x : Var} {τ : Ty} {G : Goal} : x ∈ (Goal.ex x τ G).bv := by
  rw [bv_ex]; exact List.mem_cons.mpr (Or.inl rfl)

theorem mem_bv_ex {x y : Var} {τ : Ty} {G : Goal} (h : y ∈ G.bv) : y ∈ (Goal.ex x τ G).bv := by
  rw [bv_ex]; exact List.mem_cons.mpr (Or.inr h)

end Goal

/-! ### The orders on contexts -/

namespace Ctx

theorem Le.trans {Γ₁ Γ₂ Γ₃ : Ctx} (h₁ : Γ₁.Le Γ₂) (h₂ : Γ₂.Le Γ₃) : Γ₁.Le Γ₃ := by
  intro x τ m hx
  obtain ⟨m₁, hm₁, hg₁⟩ := h₁ x τ m hx
  obtain ⟨m₂, hm₂, hg₂⟩ := h₂ x τ m₁ hm₁
  exact ⟨m₂, hm₂, fun e => hg₂ (hg₁ e)⟩

theorem le_markEq (Γ : Ctx) (t₁ t₂ : Term) : Γ.Le (Γ.markEq t₁ t₂) := by
  unfold Ctx.markEq
  split
  · exact Ctx.le_mark _ _
  · exact Ctx.Le.refl _

theorem markEq_eq_none {Γ : Ctx} {t₁ t₂ : Term} {z : Var} :
    Γ.markEq t₁ t₂ z = none ↔ Γ z = none := by
  unfold Ctx.markEq
  split
  · exact Ctx.mark_eq_none
  · exact Iff.rfl

/-- `Γ, x:τᵐ` restricted to a variable outside `Γ`. -/
theorem ext_eq_none {Γ : Ctx} {x y : Var} {τ : Ty} {m : Mode} (h : Γ.ext x τ m y = none) :
    Γ y = none ∧ y ≠ x := by
  by_cases hyx : y = x
  · rw [hyx, Ctx.ext_same] at h; cases h
  · rw [Ctx.ext_other _ _ hyx] at h; exact ⟨h, hyx⟩

theorem le_ext {Γ : Ctx} {x : Var} (hx : Γ x = none) (τ : Ty) (m : Mode) :
    Γ.Le (Γ.ext x τ m) := by
  intro y σ m' hy
  have hne : y ≠ x := fun e => by rw [e, hx] at hy; cases hy
  refine ⟨m', ?_, id⟩
  rw [Ctx.ext_other _ _ hne]
  exact hy

theorem Le.mark {Γ Γp : Ctx} (h : Γ.Le Γp) (xs : List Var) : (Γ.mark xs).Le (Γp.mark xs) := by
  intro x τ m hx
  obtain ⟨m₀, h₀, hm⟩ := Ctx.mark_eq_some.mp hx
  obtain ⟨m₁, h₁, hg⟩ := h x τ m₀ h₀
  refine ⟨_, Ctx.mark_eq_some.mpr ⟨m₁, h₁, rfl⟩, ?_⟩
  intro e
  by_cases hxs : x ∈ xs
  · rw [ite_eq_left hxs]
  · rw [ite_eq_right hxs] at hm
    rw [ite_eq_right hxs]
    exact hg (hm.symm.trans e)

theorem Le.markEq {Γ Γp : Ctx} (h : Γ.Le Γp) (t₁ t₂ : Term) :
    (Γ.markEq t₁ t₂).Le (Γp.markEq t₁ t₂) := by
  by_cases hg : Γ.gr t₁ ∨ Γ.gr t₂
  · rw [Ctx.markEq_of_ground hg, Ctx.markEq_of_ground (hg.imp h.gr h.gr)]
    exact h.mark _
  · have h₁ : ¬ Γ.gr t₁ := fun h' => hg (Or.inl h')
    have h₂ : ¬ Γ.gr t₂ := fun h' => hg (Or.inr h')
    rw [Ctx.markEq_of_not_ground h₁ h₂]
    exact h.trans (Ctx.le_markEq _ _ _)

theorem Le.ext {Γ Γp : Ctx} (h : Γ.Le Γp) (x : Var) (τ : Ty) (m : Mode) :
    (Γ.ext x τ m).Le (Γp.ext x τ m) := by
  intro y σ m' hy
  by_cases hyx : y = x
  · rw [hyx] at hy
    rw [Ctx.ext_same] at hy
    refine ⟨m', ?_, id⟩
    rw [hyx, Ctx.ext_same]
    exact hy
  · rw [Ctx.ext_other _ _ hyx] at hy
    obtain ⟨m'', h'', hg⟩ := h y σ m' hy
    refine ⟨m'', ?_, hg⟩
    rw [Ctx.ext_other _ _ hyx]
    exact h''

theorem Le.extL {Γ Γp : Ctx} (h : Γ.Le Γp) : ∀ zs : List (Var × Ty),
    (Γ.extL zs).Le (Γp.extL zs)
  | [] => h
  | z :: zs => Le.extL (h.ext z.1 z.2 .u) zs

end Ctx

namespace NCtx

/-- `Δ⁺` extends `Δ`. -/
def Le (Δ Δp : NCtx) : Prop := ∀ n σ, Δ n = some σ → Δp n = some σ

theorem Le.refl (Δ : NCtx) : Δ.Le Δ := fun _ _ h => h

theorem ext_eq_none {Δ : NCtx} {c n : Name} {τ : Ty} (h : Δ.ext c τ n = none) :
    Δ n = none ∧ n ≠ c := by
  by_cases hnc : n = c
  · rw [hnc, NCtx.ext_same] at h; cases h
  · rw [NCtx.ext_other _ hnc] at h; exact ⟨h, hnc⟩

theorem le_ext {Δ : NCtx} {c : Name} (hc : Δ c = none) (τ : Ty) : Δ.Le (Δ.ext c τ) := by
  intro n σ hn
  have hne : n ≠ c := fun e => by rw [e, hc] at hn; cases hn
  rw [NCtx.ext_other _ hne]
  exact hn

/-- v0.13: `ν` extends the world by a channel and its two ends. -/
theorem le_ext3 {Δ : NCtx} {c cp cm : Name} (hc : Δ c = none) (hcp : Δ cp = none)
    (hcm : Δ cm = none) (τ₁ τ₂ τ₃ : Ty) : Δ.Le (((Δ.ext c τ₁).ext cp τ₂).ext cm τ₃) := by
  intro n σ hn
  have hnc : n ≠ c := fun e => by rw [e, hc] at hn; cases hn
  have hncp : n ≠ cp := fun e => by rw [e, hcp] at hn; cases hn
  have hncm : n ≠ cm := fun e => by rw [e, hcm] at hn; cases hn
  rw [NCtx.ext_other _ hncm, NCtx.ext_other _ hncp, NCtx.ext_other _ hnc]
  exact hn

theorem Le.ext {Δ Δp : NCtx} (h : Δ.Le Δp) (c : Name) (τ : Ty) :
    (Δ.ext c τ).Le (Δp.ext c τ) := by
  intro n σ hn
  by_cases hnc : n = c
  · rw [hnc] at hn
    rw [NCtx.ext_same] at hn
    rw [hnc, NCtx.ext_same]
    exact hn
  · rw [NCtx.ext_other _ hnc] at hn
    rw [NCtx.ext_other _ hnc]
    exact h n σ hn

end NCtx

/-! ### Queries and argument lists under a larger context -/

section Args

variable {D : Decls} {Δ Δp : NCtx} {Γ Γp Γ₁ : Ctx}

theorem Query.le {p : PredSym} {ū : List Term} (h : Query D Δ Γ p ū Γ₁) : Γ.Le Γ₁ := by
  obtain ⟨sig, _, _, e⟩ := h
  rw [e]
  exact Ctx.le_mark _ _

/-- (query) only marks: the continuation context has the variables of `Γ`. -/
theorem Query.eq_none {p : PredSym} {ū : List Term} (h : Query D Δ Γ p ū Γ₁) {z : Var} :
    Γ₁ z = none ↔ Γ z = none := by
  obtain ⟨sig, _, _, e⟩ := h
  rw [e]
  exact Ctx.mark_eq_none

theorem QArgs.weaken {sig : List (IO × Ty)} {ū : List Term} (h : QArgs D Δ Γ sig ū)
    (hΓ : Γ.Le Γp) (hΔ : Δ.Le Δp) : QArgs D Δp Γp sig ū := by
  induction h with
  | nil => exact .nil
  | cons ht hg _ ih =>
    exact .cons ((ht.weaken hΓ).weaken_names hΔ) (fun hm => hΓ.gr (hg hm)) ih

theorem Query.weaken {p : PredSym} {ū : List Term} (h : Query D Δ Γ p ū Γ₁)
    (hΓ : Γ.Le Γp) (hΔ : Δ.Le Δp) : ∃ Γ₁p, Query D Δp Γp p ū Γ₁p ∧ Γ₁.Le Γ₁p := by
  obtain ⟨sig, hs, ha, e⟩ := h
  rw [e]
  exact ⟨_, ⟨sig, hs, ha.weaken hΓ hΔ, rfl⟩, hΓ.mark _⟩

theorem PArgs.weaken {sig : List ParamTy} {es : List Actual} (h : PArgs D Δ Γ sig es)
    (hΓ : Γ.Le Γp) (hΔ : Δ.Le Δp) : PArgs D Δp Γp sig es := by
  induction h with
  | nil => exact .nil
  | val ht hg _ ih =>
    exact .val ((ht.weaken hΓ).weaken_names hΔ) (fun hm => hΓ.gr (hg hm)) ih
  | prom _ ih => exact .prom ih

end Args

/-! ### Binders are fresh (§2.1)

The rules (recv), (wait), (exists), (newc) and (newf) ask that the bound
variable or name is not in the context. Hence no binder of a typed process is
in the context of its judgment, at any depth. -/

section Fresh

variable {D : Decls} {O : VSet} {Γ : Ctx} {Δ : NCtx} {Pi : PCtx} {P : Proc}

theorem Typed.bv_fresh (h : Typed D O Γ Δ Pi P) : ∀ y, y ∈ P.bv → Γ y = none := by
  induction h with
  | nil _ _ => intro y hy; rw [Proc.bv_nil] at hy; cases hy
  | send _ _ _ _ _ ih => intro y hy; rw [Proc.bv_send] at hy; exact ih y hy
  | recv _ _ hx _ _ _ ih =>
    intro y hy
    rw [Proc.bv_recv] at hy
    rcases List.mem_cons.mp hy with hy' | hy'
    · rw [hy']; exact hx
    · exact (Ctx.ext_eq_none (ih y hy')).1
  | unify _ _ _ ih =>
    intro y hy; rw [Proc.bv_unify] at hy; exact Ctx.markEq_eq_none.mp (ih y hy)
  | bind _ _ _ _ ih => intro y hy; rw [Proc.bv_bind] at hy; exact ih y hy
  | wait _ _ hx _ _ ih =>
    intro y hy
    rw [Proc.bv_wait] at hy
    rcases List.mem_cons.mp hy with hy' | hy'
    · rw [hy']; exact hx
    · exact (Ctx.ext_eq_none (ih y hy')).1
  | call _ _ _ _ _ ih =>
    intro y hy; rw [Proc.bv_call] at hy; exact Ctx.mark_eq_none.mp (ih y hy)
  | spawn _ _ _ _ _ _ ih => intro y hy; rw [Proc.bv_spawn] at hy; exact ih y hy
  | once hq _ ih =>
    intro y hy; rw [Proc.bv_once] at hy; exact hq.eq_none.mp (ih y hy)
  | ite hq _ _ ih₁ ih₂ =>
    intro y hy
    rw [Proc.bv_ite] at hy
    rcases List.mem_append.mp hy with hy' | hy'
    · exact hq.eq_none.mp (ih₁ y hy')
    · exact ih₂ y hy'
  | all _ _ _ _ _ _ _ ih =>
    intro y hy; rw [Proc.bv_all] at hy; exact Ctx.mark_eq_none.mp (ih y hy)
  | par _ _ _ ih₁ ih₂ =>
    intro y hy
    rw [Proc.bv_par] at hy
    rcases List.mem_append.mp hy with hy' | hy'
    · exact ih₁ y hy'
    · exact ih₂ y hy'
  | newc _ _ ih => intro y hy; rw [Proc.bv_newc] at hy; exact ih y hy
  | newf _ _ _ ih => intro y hy; rw [Proc.bv_newf] at hy; exact ih y hy
  | ex hx _ _ ih =>
    intro y hy
    rw [Proc.bv_ex] at hy
    rcases List.mem_cons.mp hy with hy' | hy'
    · rw [hy']; exact hx
    · exact (Ctx.ext_eq_none (ih y hy')).1
  | sendc _ _ _ _ _ _ _ _ ih => intro y hy; exact ih y hy
  | @recvc Γ Δ Pi k x ys τ σs P _ _ hx _ hys _ _ _ _ ih =>
    intro y hy
    have hy' : y ∈ x :: (ys ++ P.bv) := hy
    rcases List.mem_cons.mp hy' with e | hy'
    · rw [e]; exact hx
    · rcases List.mem_append.mp hy' with hy' | hy'
      · exact (hys y hy').1
      · exact (Ctx.ext_eq_none (ih y hy')).1
  | @on Γ Δ Pi k x ys τ σs P Q _ _ hx _ hys _ _ _ _ _ ih₁ ih₂ =>
    intro y hy
    have hy' : y ∈ x :: (ys ++ (P.bv ++ Q.bv)) := hy
    rcases List.mem_cons.mp hy' with e | hy'
    · rw [e]; exact hx
    · rcases List.mem_append.mp hy' with hy' | hy'
      · exact (hys y hy').1
      · rcases List.mem_append.mp hy' with hy' | hy'
        · exact (Ctx.ext_eq_none (ih₁ y hy')).1
        · exact ih₂ y hy'
  | group _ _ _ _ _ _ _ _ ih => intro y hy; exact ih y hy
  | newce _ _ _ _ _ _ _ ih => intro y hy; exact ih y hy

theorem Typed.bn_fresh (h : Typed D O Γ Δ Pi P) : ∀ c, c ∈ P.bn → Δ c = none := by
  induction h with
  | nil _ _ => intro c hc; rw [Proc.bn_nil] at hc; cases hc
  | send _ _ _ _ _ ih => intro c hc; rw [Proc.bn_act] at hc; exact ih c hc
  | recv _ _ _ _ _ _ ih => intro c hc; rw [Proc.bn_act] at hc; exact ih c hc
  | unify _ _ _ ih => intro c hc; rw [Proc.bn_act] at hc; exact ih c hc
  | bind _ _ _ _ ih => intro c hc; rw [Proc.bn_act] at hc; exact ih c hc
  | wait _ _ _ _ _ ih => intro c hc; rw [Proc.bn_act] at hc; exact ih c hc
  | call _ _ _ _ _ ih => intro c hc; rw [Proc.bn_act] at hc; exact ih c hc
  | spawn _ _ _ _ _ _ ih => intro c hc; rw [Proc.bn_act] at hc; exact ih c hc
  | once _ _ ih => intro c hc; rw [Proc.bn_act] at hc; exact ih c hc
  | ite _ _ _ ih₁ ih₂ =>
    intro c hc
    rw [Proc.bn_ite] at hc
    rcases List.mem_append.mp hc with hc' | hc'
    · exact ih₁ c hc'
    · exact ih₂ c hc'
  | all _ _ _ _ _ _ _ ih => intro c hc; rw [Proc.bn_act] at hc; exact ih c hc
  | par _ _ _ ih₁ ih₂ =>
    intro c hc
    rw [Proc.bn_par] at hc
    rcases List.mem_append.mp hc with hc' | hc'
    · exact ih₁ c hc'
    · exact ih₂ c hc'
  | newc hfresh _ ih =>
    intro c' hc
    rw [Proc.bn_newc] at hc
    rcases List.mem_cons.mp hc with hc' | hc'
    · rw [hc']; exact hfresh
    · exact (NCtx.ext_eq_none (ih c' hc')).1
  | newf hfresh _ _ ih =>
    intro c' hc
    rw [Proc.bn_newf] at hc
    rcases List.mem_cons.mp hc with hc' | hc'
    · rw [hc']; exact hfresh
    · exact (NCtx.ext_eq_none (ih c' hc')).1
  | ex _ _ _ ih => intro c hc; rw [Proc.bn_ex] at hc; exact ih c hc
  | sendc _ _ _ _ _ _ _ _ ih => intro c hc; exact ih c hc
  | recvc _ _ _ _ _ _ _ _ _ ih => intro c hc; exact ih c hc
  | @on Γ Δ Pi k x ys τ σs P Q _ _ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    intro c hc
    have hc' : c ∈ P.bn ++ Q.bn := hc
    rcases List.mem_append.mp hc' with hc' | hc'
    · exact ih₁ c hc'
    · exact ih₂ c hc'
  | group _ _ _ _ _ _ _ _ ih => intro c hc; exact ih c hc
  | @newce Γ Δ Pi c cp cm μ κ P hc hcp hcm _ _ _ _ ih =>
    intro c' hc'
    have hc'' : c' ∈ c :: cp :: cm :: P.bn := hc'
    rcases List.mem_cons.mp hc'' with e | h₁
    · rw [e]; exact hc
    · rcases List.mem_cons.mp h₁ with e | h₂
      · rw [e]; exact hcp
      · rcases List.mem_cons.mp h₂ with e | h₃
        · rw [e]; exact hcm
        · exact (NCtx.ext_eq_none (NCtx.ext_eq_none (NCtx.ext_eq_none (ih c' h₃)).1).1).1

theorem PTyped.bv_fresh {G : Goal} (h : PTyped D Δ O Γ G) : ∀ y, y ∈ G.bv → Γ y = none := by
  induction h with
  | nil _ => intro y hy; rw [Goal.bv_nil] at hy; cases hy
  | unify _ _ _ ih =>
    intro y hy; rw [Goal.bv_unify] at hy; exact Ctx.markEq_eq_none.mp (ih y hy)
  | call hq _ ih =>
    intro y hy; rw [Goal.bv_call] at hy; exact hq.eq_none.mp (ih y hy)
  | ex hx _ ih =>
    intro y hy
    rw [Goal.bv_ex] at hy
    rcases List.mem_cons.mp hy with hy' | hy'
    · rw [hy']; exact hx
    · exact (Ctx.ext_eq_none (ih y hy')).1
  | neg _ _ _ ih => intro y hy; exact ih y hy
  | @agg O Γ Γ₁ k d zs p ū G τ hz _ _ _ _ _ _ _ ih =>
    intro y hy
    have hy' : y ∈ zs.map Prod.fst ++ G.bv := hy
    rcases List.mem_append.mp hy' with h | h
    · obtain ⟨z, hz', rfl⟩ := List.mem_map.mp h
      exact hz z hz'
    · exact Ctx.mark_eq_none.mp (ih y h)

end Fresh

/-! ### Lemma 4(ii): monotonicity and weakening -/

section Weaken

variable {D : Decls} {O : VSet} {Γ : Ctx} {Δ : NCtx} {Pi : PCtx} {P : Proc}

/-- Lemma 4(ii) for `Γ` and `Δ` together. `Γ.Le Γp` says that `Γp` is `Γ`
with some `ᵘ` entries changed to `ᵍ`, possibly extended; `Δ.Le Δp` that `Δp`
extends `Δ`. The two freshness hypotheses are the named form of "extended by
variables not occurring in `P`" and "names that are not bound in `P`". -/
theorem Typed.weaken (h : Typed D O Γ Δ Pi P) :
    ∀ {Γp : Ctx} {Δp : NCtx}, Γ.Le Γp → Δ.Le Δp →
      (∀ x, x ∈ P.bv → Γp x = none) → (∀ c, c ∈ P.bn → Δp c = none) →
      Typed D O Γp Δp Pi P := by
  induction h with
  | nil ho hpi =>
    intro Γp Δp hΓ _ _ _
    exact .nil (fun x hx => hΓ.isG (ho x hx)) hpi
  | send hk gk ht gt _ ih =>
    intro Γp Δp hΓ hΔ hbv hbn
    exact .send ((hk.weaken hΓ).weaken_names hΔ) (hΓ.gr gk)
      ((ht.weaken hΓ).weaken_names hΔ) (hΓ.gr gt)
      (ih hΓ hΔ (fun x hx => hbv x (Proc.mem_bv_act hx))
        (fun c hc => hbn c (Proc.mem_bn_act hc)))
  | @recv Γ Δ Pi k x τ P hk gk hx hpi hτm hP ih =>
    intro Γp Δp hΓ hΔ hbv hbn
    have hx' : Γp x = none := hbv x Proc.mem_bv_recv
    refine .recv ((hk.weaken hΓ).weaken_names hΔ) (hΓ.gr gk) hx' hpi hτm
      (ih (hΓ.ext x τ .g) hΔ (fun y hy => ?_) (fun c hc => hbn c (Proc.mem_bn_act hc)))
    rw [Ctx.ext_other _ _ (Ctx.ext_eq_none (hP.bv_fresh y hy)).2]
    exact hbv y (Proc.mem_bv_act hy)
  | unify h₁ h₂ _ ih =>
    intro Γp Δp hΓ hΔ hbv hbn
    exact .unify ((h₁.weaken hΓ).weaken_names hΔ) ((h₂.weaken hΓ).weaken_names hΔ)
      (ih (hΓ.markEq _ _) hΔ
        (fun x hx => Ctx.markEq_eq_none.mpr (hbv x (Proc.mem_bv_act hx)))
        (fun c hc => hbn c (Proc.mem_bn_act hc)))
  | bind hw ht gt _ ih =>
    intro Γp Δp hΓ hΔ hbv hbn
    exact .bind hw ((ht.weaken hΓ).weaken_names hΔ) (hΓ.gr gt)
      (ih hΓ hΔ (fun x hx => hbv x (Proc.mem_bv_act hx))
        (fun c hc => hbn c (Proc.mem_bn_act hc)))
  | @wait Γ Δ Pi k x τ P hk gk hx hpi hP ih =>
    intro Γp Δp hΓ hΔ hbv hbn
    have hx' : Γp x = none := hbv x Proc.mem_bv_wait
    refine .wait ((hk.weaken hΓ).weaken_names hΔ) (hΓ.gr gk) hx' hpi
      (ih (hΓ.ext x τ .g) hΔ (fun y hy => ?_) (fun c hc => hbn c (Proc.mem_bn_act hc)))
    rw [Ctx.ext_other _ _ (Ctx.ext_eq_none (hP.bv_fresh y hy)).2]
    exact hbv y (Proc.mem_bv_act hy)
  | call hs ha hnd hcaps _ ih =>
    intro Γp Δp hΓ hΔ hbv hbn
    exact .call hs (ha.weaken hΓ hΔ) hnd hcaps
      (ih (hΓ.mark _) hΔ
        (fun x hx => Ctx.mark_eq_none.mpr (hbv x (Proc.mem_bv_act hx)))
        (fun c hc => hbn c (Proc.mem_bn_act hc)))
  | spawn hs hai ha hnd hcaps _ ih =>
    intro Γp Δp hΓ hΔ hbv hbn
    exact .spawn hs hai (ha.weaken hΓ hΔ) hnd hcaps
      (ih hΓ hΔ (fun x hx => hbv x (Proc.mem_bv_act hx))
        (fun c hc => hbn c (Proc.mem_bn_act hc)))
  | once hq _ ih =>
    intro Γp Δp hΓ hΔ hbv hbn
    obtain ⟨Γ₁p, hq', hΓ₁⟩ := hq.weaken hΓ hΔ
    exact .once hq'
      (ih hΓ₁ hΔ (fun x hx => hq'.eq_none.mpr (hbv x (Proc.mem_bv_act hx)))
        (fun c hc => hbn c (Proc.mem_bn_act hc)))
  | ite hq _ _ ih₁ ih₂ =>
    intro Γp Δp hΓ hΔ hbv hbn
    obtain ⟨Γ₁p, hq', hΓ₁⟩ := hq.weaken hΓ hΔ
    exact .ite hq'
      (ih₁ hΓ₁ hΔ (fun x hx => hq'.eq_none.mpr (hbv x (Proc.mem_bv_ite_left hx)))
        (fun c hc => hbn c (Proc.mem_bn_ite_left hc)))
      (ih₂ hΓ hΔ (fun x hx => hbv x (Proc.mem_bv_ite_right hx))
        (fun c hc => hbn c (Proc.mem_bn_ite_right hc)))
  | all hq ht gt hd hnf hgpu _ ih =>
    intro Γp Δp hΓ hΔ hbv hbn
    obtain ⟨Γ₁p, hq', hΓ₁⟩ := hq.weaken hΓ hΔ
    exact .all hq' ((ht.weaken hΓ₁).weaken_names hΔ) (hΓ₁.gr gt)
      ((hd.weaken hΓ).weaken_names hΔ) hnf hgpu
      (ih (hΓ.mark _) hΔ
        (fun x hx => Ctx.mark_eq_none.mpr (hbv x (Proc.mem_bv_act hx)))
        (fun c hc => hbn c (Proc.mem_bn_act hc)))
  | par hs _ _ ih₁ ih₂ =>
    intro Γp Δp hΓ hΔ hbv hbn
    exact .par hs
      (ih₁ hΓ hΔ (fun x hx => hbv x (Proc.mem_bv_par_left hx))
        (fun c hc => hbn c (Proc.mem_bn_par_left hc)))
      (ih₂ hΓ hΔ (fun x hx => hbv x (Proc.mem_bv_par_right hx))
        (fun c hc => hbn c (Proc.mem_bn_par_right hc)))
  | @newc Γ Δ Pi c τ κ P hc hP ih =>
    intro Γp Δp hΓ hΔ hbv hbn
    have hc' : Δp c = none := hbn c Proc.mem_bn_newc_self
    refine .newc hc'
      (ih hΓ (hΔ.ext c _) (fun x hx => hbv x (Proc.mem_bv_newc hx)) (fun c' hc'' => ?_))
    rw [NCtx.ext_other _ (NCtx.ext_eq_none (hP.bn_fresh c' hc'')).2]
    exact hbn c' (Proc.mem_bn_newc hc'')
  | @newf Γ Δ Pi φ τ P hφ hpi hP ih =>
    intro Γp Δp hΓ hΔ hbv hbn
    have hφ' : Δp φ = none := hbn φ Proc.mem_bn_newf_self
    refine .newf hφ' hpi
      (ih hΓ (hΔ.ext φ _) (fun x hx => hbv x (Proc.mem_bv_newf hx)) (fun c' hc'' => ?_))
    rw [NCtx.ext_other _ (NCtx.ext_eq_none (hP.bn_fresh c' hc'')).2]
    exact hbn c' (Proc.mem_bn_newf hc'')
  | @ex Γ Δ Pi x τ P hx hpi hP ih =>
    intro Γp Δp hΓ hΔ hbv hbn
    have hx' : Γp x = none := hbv x Proc.mem_bv_ex_self
    refine .ex hx' hpi
      (ih (hΓ.ext x τ .u) hΔ (fun y hy => ?_) (fun c hc => hbn c (Proc.mem_bn_ex hc)))
    rw [Ctx.ext_other _ _ (Ctx.ext_eq_none (hP.bv_fresh y hy)).2]
    exact hbv y (Proc.mem_bv_ex hy)
  | sendc hk gk ht gt hnd hlen hcaps _ ih =>
    intro Γp Δp hΓ hΔ hbv hbn
    exact .sendc (hk.imp (fun h => (h.weaken hΓ).weaken_names hΔ)
        (fun h => (h.weaken hΓ).weaken_names hΔ))
      (hΓ.gr gk) ((ht.weaken hΓ).weaken_names hΔ) (hΓ.gr gt) hnd hlen hcaps
      (ih hΓ hΔ (fun x hx => hbv x (Proc.mem_bv_act hx))
        (fun c hc => hbn c (Proc.mem_bn_act hc)))
  | @recvc Γ Δ Pi k x ys τ σs P hk gk hx hpi hys hnd hlen hτm hP ih =>
    intro Γp Δp hΓ hΔ hbv hbn
    have hx' : Γp x = none := hbv x List.mem_cons_self
    have hys' : ∀ y, y ∈ ys → Γp y = none ∧ Pi (.pvar y) = none := fun y hy =>
      ⟨hbv y (List.mem_cons_of_mem _ (List.mem_append_left _ hy)), (hys y hy).2⟩
    refine .recvc (hk.imp (fun h => (h.weaken hΓ).weaken_names hΔ)
        (fun h => (h.weaken hΓ).weaken_names hΔ))
      (hΓ.gr gk) hx' hpi hys' hnd hlen hτm
      (ih (hΓ.ext x _ .g) hΔ (fun y hy => ?_) (fun c hc => hbn c hc))
    rw [Ctx.ext_other _ _ (Ctx.ext_eq_none (hP.bv_fresh y hy)).2]
    exact hbv y (List.mem_cons_of_mem _ (List.mem_append_right _ hy))
  | @on Γ Δ Pi k x ys τ σs P Q hk gk hx hpi hys hnd hlen hτm hP hQ ih₁ ih₂ =>
    intro Γp Δp hΓ hΔ hbv hbn
    have hx' : Γp x = none := hbv x List.mem_cons_self
    have hys' : ∀ y, y ∈ ys → Γp y = none ∧ Pi (.pvar y) = none := fun y hy =>
      ⟨hbv y (List.mem_cons_of_mem _ (List.mem_append_left _ hy)), (hys y hy).2⟩
    refine .on (hk.imp (fun h => (h.weaken hΓ).weaken_names hΔ)
        (fun h => (h.weaken hΓ).weaken_names hΔ))
      (hΓ.gr gk) hx' hpi hys' hnd hlen hτm
      (ih₁ (hΓ.ext x _ .g) hΔ (fun y hy => ?_) (fun c hc => hbn c (List.mem_append_left _ hc)))
      (ih₂ hΓ hΔ (fun y hy => hbv y (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_append_right _ hy))))
        (fun c hc => hbn c (List.mem_append_right _ hc)))
    rw [Ctx.ext_other _ _ (Ctx.ext_eq_none (hP.bv_fresh y hy)).2]
    exact hbv y (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hy)))
  | group hs hai ha hnd hcaps hw hpw _ ih =>
    intro Γp Δp hΓ hΔ hbv hbn
    exact .group hs hai (ha.weaken hΓ hΔ) hnd hcaps hw hpw
      (ih hΓ hΔ (fun x hx => hbv x (Proc.mem_bv_act hx))
        (fun c hc => hbn c (Proc.mem_bn_act hc)))
  | @newce Γ Δ Pi c cp cm μ κ P hc hcp hcm h₁ h₂ h₃ hP ih =>
    intro Γp Δp hΓ hΔ hbv hbn
    have hc' : Δp c = none := hbn c List.mem_cons_self
    have hcp' : Δp cp = none := hbn cp (List.mem_cons_of_mem _ List.mem_cons_self)
    have hcm' : Δp cm = none :=
      hbn cm (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    refine .newce hc' hcp' hcm' h₁ h₂ h₃
      (ih hΓ (((hΔ.ext c _).ext cp _).ext cm _) (fun x hx => hbv x hx) (fun c' hc'' => ?_))
    have e := hP.bn_fresh c' hc''
    rw [NCtx.ext_other _ (NCtx.ext_eq_none e).2,
      NCtx.ext_other _ (NCtx.ext_eq_none (NCtx.ext_eq_none e).1).2,
      NCtx.ext_other _ (NCtx.ext_eq_none (NCtx.ext_eq_none (NCtx.ext_eq_none e).1).1).2]
    exact hbn c' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc'')))

/-- **Lemma 4(ii), value context.** If `O;Γ;Δ;Π ⊢ P` and `Γ⁺` is `Γ` with
some `ᵘ` entries changed to `ᵍ`, possibly extended by variables that are not
bound in `P`, then `O;Γ⁺;Δ;Π ⊢ P`. (A variable of `Γ⁺ ∖ Γ` cannot occur free
in `P`, so "not occurring in `P`" is "not bound in `P`".) -/
theorem lemma4_ii (h : Typed D O Γ Δ Pi P) {Γp : Ctx} (hΓ : Γ.Le Γp)
    (hbv : ∀ x, x ∈ P.bv → Γp x = none) : Typed D O Γp Δ Pi P :=
  h.weaken hΓ (NCtx.Le.refl Δ) hbv h.bn_fresh

/-- **Lemma 4(ii), name context.** If `Δ⁺` extends `Δ` by names that are not
bound in `P`, then `O;Γ;Δ⁺;Π ⊢ P`. -/
theorem lemma4_ii_names (h : Typed D O Γ Δ Pi P) {Δp : NCtx} (hΔ : Δ.Le Δp)
    (hbn : ∀ c, c ∈ P.bn → Δp c = none) : Typed D O Γ Δp Pi P :=
  h.weaken (Ctx.Le.refl Γ) hΔ h.bv_fresh hbn

/-- Lemma 4(ii) for the pure judgment (used by Lemma 2ₚ(p) and Lemma 5). -/
theorem PTyped.weaken {G : Goal} (h : PTyped D Δ O Γ G) {Δp : NCtx} (hΔ : Δ.Le Δp) :
    ∀ {Γp : Ctx}, Γ.Le Γp → (∀ x, x ∈ G.bv → Γp x = none) → PTyped D Δp O Γp G := by
  induction h with
  | nil ho =>
    intro Γp hΓ _
    exact .nil (fun x hx => hΓ.isG (ho x hx))
  | unify h₁ h₂ _ ih =>
    intro Γp hΓ hbv
    exact .unify ((h₁.weaken hΓ).weaken_names hΔ) ((h₂.weaken hΓ).weaken_names hΔ)
      (ih (hΓ.markEq _ _)
        (fun x hx => Ctx.markEq_eq_none.mpr (hbv x (Goal.mem_bv_unify hx))))
  | call hq _ ih =>
    intro Γp hΓ hbv
    obtain ⟨Γ₁p, hq', hΓ₁⟩ := hq.weaken hΓ hΔ
    exact .call hq' (ih hΓ₁ (fun x hx => hq'.eq_none.mpr (hbv x (Goal.mem_bv_call hx))))
  | @ex O Γ x τ G hx hG ih =>
    intro Γp hΓ hbv
    have hx' : Γp x = none := hbv x Goal.mem_bv_ex_self
    refine .ex hx' (ih (hΓ.ext x τ .u) (fun y hy => ?_))
    rw [Ctx.ext_other _ _ (Ctx.ext_eq_none (hG.bv_fresh y hy)).2]
    exact hbv y (Goal.mem_bv_ex hy)
  | neg hq hgr _ ih =>
    intro Γp hΓ hbv
    obtain ⟨Γ₁p, hq', _⟩ := hq.weaken hΓ hΔ
    exact .neg hq' (fun u hu => hΓ.gr (hgr u hu)) (ih hΓ (fun x hx => hbv x hx))
  | @agg O Γ Γ₁ k d zs p ū G τ hz hnd hq hgr hgz hres hd _ ih =>
    intro Γp hΓ hbv
    have hbv' : ∀ x, x ∈ zs.map Prod.fst ++ G.bv → Γp x = none := hbv
    obtain ⟨Γ₁p, hq', hΓ₁⟩ := hq.weaken (hΓ.extL zs) hΔ
    refine .agg (fun z hz' => hbv' z.1 (List.mem_append_left _ (List.mem_map.mpr ⟨z, hz', rfl⟩)))
      hnd hq' (fun x hx hn => hΓ.isG (hgr x hx hn)) (fun z hz' => hΓ₁.isG (hgz z hz')) hres
      ((hd.weaken hΓ).weaken_names hΔ) (ih (hΓ.mark _) (fun x hx => ?_))
    exact Ctx.mark_eq_none.mpr (hbv' x (List.mem_append_right _ hx))

/-- Lemma 4(ii), last sentence: a realization under `Δ` is a realization
under `Δ⁺`. -/
theorem Realizes.weaken_names {ρ : Subst} {Γ' : Ctx} (h : Realizes D Δ Pi ρ Γ Γ')
    {Δp : NCtx} (hΔ : Δ.Le Δp) : Realizes D Δp Pi ρ Γ Γ' where
  dom_eq := h.dom_eq
  allU := h.allU
  mixed := h.mixed
  ground := fun x τ hx => (h.ground x τ hx).weaken_names hΔ
  unbound := fun x τ hx => (h.unbound x τ hx).weaken_names hΔ

end Weaken

/-! ### Obligations -/

section Obligations

variable {D : Decls} {Δ : NCtx} {O : VSet} {Γ : Ctx} {Pi : PCtx} {P : Proc} {G : Goal}

/-- Judgments depend on the obligation as a set. -/
theorem Typed.congr_obl {O' : VSet} (h : Typed D O Γ Δ Pi P) (e : ∀ x, O x ↔ O' x) :
    Typed D O' Γ Δ Pi P := by
  have hO : O = O' := funext fun x => propext (e x)
  rw [← hO]
  exact h

theorem PTyped.congr_obl {O' : VSet} (h : PTyped D Δ O Γ G) (e : ∀ x, O x ↔ O' x) :
    PTyped D Δ O' Γ G := by
  have hO : O = O' := funext fun x => propext (e x)
  rw [← hO]
  exact h

/-- **Lemma 2ₚ(o).** *Obligations may be extended by ground variables.* If
`O;Γ;Δ ⊢ₚ G` and `X ⊆ {x | Γ(x) = τᵍ}`, then `O ∪ X;Γ;Δ ⊢ₚ G`. -/
theorem lemma2p_o (h : PTyped D Δ O Γ G) :
    ∀ {X : VSet}, (∀ x, X x → Γ.isG x = true) → PTyped D Δ (fun x => O x ∨ X x) Γ G := by
  induction h with
  | nil ho =>
    intro X hX
    refine .nil (fun x hx => ?_)
    rcases hx with hx | hx
    · exact ho x hx
    · exact hX x hx
  | unify h₁ h₂ _ ih =>
    intro X hX
    exact .unify h₁ h₂ (ih (fun x hx => (Ctx.le_markEq _ _ _).isG (hX x hx)))
  | call hq _ ih =>
    intro X hX
    exact .call hq (ih (fun x hx => hq.le.isG (hX x hx)))
  | @ex O Γ x τ G hx _ ih =>
    intro X hX
    have hX' : ∀ y, X y → (Γ.ext x τ .u).isG y = true :=
      fun y hy => (Ctx.le_ext hx τ .u).isG (hX y hy)
    refine .ex hx ((ih hX').congr_obl (fun y => ?_))
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    · rintro ((h | h) | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
  | neg hq hgr _ ih => intro X hX; exact .neg hq hgr (ih hX)
  | agg hz hnd hq hgr hgz hres hd _ ih =>
    intro X hX
    exact .agg hz hnd hq hgr hgz hres hd (ih (fun x hx => (Ctx.le_mark _ _).isG (hX x hx)))

/-- Lemma 2ₚ(o), the converse direction: obligations may be removed. -/
theorem PTyped.anti_obl (h : PTyped D Δ O Γ G) :
    ∀ {O' : VSet}, (∀ x, O' x → O x) → PTyped D Δ O' Γ G := by
  induction h with
  | nil ho =>
    intro O' hs
    exact .nil (fun x hx => ho x (hs x hx))
  | unify h₁ h₂ _ ih =>
    intro O' hs
    exact .unify h₁ h₂ (ih hs)
  | call hq _ ih =>
    intro O' hs
    exact .call hq (ih hs)
  | ex hx _ ih =>
    intro O' hs
    refine .ex hx (ih (fun y hy => ?_))
    rcases hy with hy | hy
    · exact Or.inl (hs y hy)
    · exact Or.inr hy
  | neg hq hgr _ ih => intro O' hs; exact .neg hq hgr (ih hs)
  | agg hz hnd hq hgr hgz hres hd _ ih =>
    intro O' hs; exact .agg hz hnd hq hgr hgz hres hd (ih hs)

end Obligations

/-! ### Lemma 9: canonical forms -/

section Canonical

variable {D : Decls} {Δ : NCtx}

/-- A constant has a base type or a data type. -/
theorem Decls.constTy_cases (D : Decls) {a : Const} {τ : Ty} (h : D.ConstTy a τ) :
    (∃ b, τ = .base b) ∨ (∃ d args, τ = .data d args) := by
  cases h with
  | int => exact Or.inl ⟨_, rfl⟩
  | intRat => exact Or.inl ⟨_, rfl⟩
  | rat _ => exact Or.inl ⟨_, rfl⟩
  | str => exact Or.inl ⟨_, rfl⟩
  | sym _ _ _ _ => exact Or.inr ⟨_, _, rfl⟩

/-- **Lemma 9**, channels. If `·;Δ ⊢ v : ch(τ)` then `v = c` for some `c`
with `c : ch(τ) ∈ Δ`. (A term typed in the empty context is ground, so the
hypothesis "`v` is ground" of the specification is not needed.) -/
theorem lemma9_ch {v : Term} {τ : Ty} (h : HasTy D Δ Ctx.empty v (.ch τ)) :
    ∃ c, v = .name c ∧ Δ c = some (.ch τ) := by
  cases h with
  | var h => rw [Ctx.empty_apply] at h; cases h
  | const h =>
    rcases D.constTy_cases h with ⟨b, hb⟩ | ⟨d, args, hd⟩
    · cases hb
    · cases hd
  | chan h => exact ⟨_, rfl, h⟩

/-- **Lemma 9**, futures. -/
theorem lemma9_fut {v : Term} {τ : Ty} (h : HasTy D Δ Ctx.empty v (.fut τ)) :
    ∃ φ, v = .name φ ∧ Δ φ = some (.fut τ) := by
  cases h with
  | var h => rw [Ctx.empty_apply] at h; cases h
  | const h =>
    rcases D.constTy_cases h with ⟨b, hb⟩ | ⟨d, args, hd⟩
    · cases hb
    · cases hd
  | fut h => exact ⟨_, rfl, h⟩

/-- **Lemma 9**, sets: a value of type `set(τ)` is a set value whose elements
are values of type `τ`. -/
theorem lemma9_set {v : Term} {τ : Ty} (h : HasTy D Δ Ctx.empty v (.set τ)) :
    ∃ vs, v = .setv vs ∧ ∀ u, u ∈ vs → HasTy D Δ Ctx.empty u τ := by
  cases h with
  | var h => rw [Ctx.empty_apply] at h; cases h
  | const h =>
    rcases D.constTy_cases h with ⟨b, hb⟩ | ⟨d, args, hd⟩
    · cases hb
    · cases hd
  | set h _ => exact ⟨_, rfl, h⟩

end Canonical

end StreamLog
