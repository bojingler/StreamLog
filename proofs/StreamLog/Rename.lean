/-
StreamLog v0.10.1, §2.1, §1.7 and §3.1: typing is invariant under renaming.

The specification types a clause as an α-equivalence class, and the rules
R-PROC and S-CALL take a *variant* of it: the clause with its variables, and
the names bound in it, renamed apart (§1.7). The development types each
representative, so until here "a variant of a well-typed clause is
well-typed" was a hypothesis (`Program.Ok`, fields `pureOk` and `procOk`).

A renaming here is a bijection of the variables and one of the names, given
with their inverses (`Ren`). Applied to every occurrence, binders included,
it preserves every judgment: `Γ;Δ ⊢ t : τ`, `Γ;Δ ⊢q p(ū) ⇒ Γ₁`,
`O;Γ;Δ ⊢ₚ G` and `O;Γ;Δ;Π ⊢ P`, with the contexts renamed along
(`HasTy.ren`, `Query.ren`, `PTyped.ren`, `Typed.ren`). A renaming touches no
type and no instance recorded at a call.

From it: a variant of a well-typed clause is well-typed
(`PureClauseOk.ren`, `ProcClauseOk.ren`; the names of `Ext` are left alone,
since a clause body sees them free). `Program.OkC` states the standing
hypotheses as the specification does, on the clauses as written, with the
variants that the rules take being variants of them in this sense
(`Program.VariantsOf`); it implies `Program.Ok` (`Program.OkC.ok`), so
Theorem 1 holds under it (`theorem1_clauses`, `theorem1_closed_clauses`).
-/
import StreamLog.Closed

namespace StreamLog

/-! ### Renamings -/

/-- A bijection of the natural numbers, with its inverse: a renaming of
variables, or one of names. -/
structure Ren where
  f : Nat → Nat
  g : Nat → Nat
  gf : ∀ x, g (f x) = x
  fg : ∀ x, f (g x) = x

namespace Ren

/-- The identity renaming. -/
def id : Ren := ⟨fun x => x, fun x => x, fun _ => rfl, fun _ => rfl⟩

/-- The inverse renaming. -/
def inv (ρ : Ren) : Ren := ⟨ρ.g, ρ.f, ρ.fg, ρ.gf⟩

theorem f_inj (ρ : Ren) {x y : Nat} (h : ρ.f x = ρ.f y) : x = y := by
  rw [← ρ.gf x, h, ρ.gf]

theorem g_eq_iff (ρ : Ren) {x y : Nat} : ρ.g y = x ↔ y = ρ.f x := by
  constructor
  · intro h; rw [← h, ρ.fg]
  · intro h; rw [h, ρ.gf]

theorem mem_map_iff (ρ : Ren) {xs : List Nat} {y : Nat} : y ∈ xs.map ρ.f ↔ ρ.g y ∈ xs := by
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    rw [ρ.gf]; exact hx
  · intro h
    exact List.mem_map.mpr ⟨ρ.g y, h, ρ.fg y⟩

theorem nodup_map (ρ : Ren) {xs : List Nat} (h : xs.Nodup) : (xs.map ρ.f).Nodup :=
  List.Pairwise.map ρ.f (fun _ _ hne e => hne (ρ.f_inj e)) h

end Ren

/-! ### Renaming of syntax -/

mutual
/-- `t` with its variables renamed by `ρ` and its names by `ν`. -/
def Term.ren (ρ ν : Ren) : Term → Term
  | .var x => .var (ρ.f x)
  | .const a => .const a
  | .con g args => .con g (Term.renL ρ ν args)
  | .name n => .name (ν.f n)
  | .setv vs => .setv (Term.renL ρ ν vs)
def Term.renL (ρ ν : Ren) : List Term → List Term
  | [] => []
  | t :: ts => t.ren ρ ν :: Term.renL ρ ν ts
end

theorem Term.renL_eq_map (ρ ν : Ren) : ∀ ts : List Term, Term.renL ρ ν ts = ts.map (Term.ren ρ ν)
  | [] => rfl
  | t :: ts => by simp only [Term.renL, List.map]; rw [Term.renL_eq_map ρ ν ts]

mutual
theorem Term.vars_ren (ρ ν : Ren) : ∀ t : Term, (t.ren ρ ν).vars = t.vars.map ρ.f
  | .var _ => rfl
  | .const _ => rfl
  | .con _ args => by simp only [Term.ren, Term.vars]; exact Term.varsL_renL ρ ν args
  | .name _ => rfl
  | .setv vs => by simp only [Term.ren, Term.vars]; exact Term.varsL_renL ρ ν vs
theorem Term.varsL_renL (ρ ν : Ren) :
    ∀ ts : List Term, Term.varsL (Term.renL ρ ν ts) = (Term.varsL ts).map ρ.f
  | [] => rfl
  | t :: ts => by
    simp only [Term.renL, Term.varsL, List.map_append]
    rw [Term.vars_ren ρ ν t, Term.varsL_renL ρ ν ts]
end

theorem Term.varsL_map_ren (ρ ν : Ren) (ts : List Term) :
    Term.varsL (ts.map (Term.ren ρ ν)) = (Term.varsL ts).map ρ.f := by
  rw [← Term.renL_eq_map]; exact Term.varsL_renL ρ ν ts

/-- A capability `φ!` or a promise variable, renamed. -/
def Cap.ren (ρ ν : Ren) : Cap → Cap
  | .fut φ => .fut (ν.f φ)
  | .pvar y => .pvar (ρ.f y)

theorem Cap.ren_inv_ren (ρ ν : Ren) : ∀ w : Cap, (w.ren ρ ν).ren ρ.inv ν.inv = w
  | .fut φ => by simp [Cap.ren, Ren.inv, ν.gf]
  | .pvar y => by simp [Cap.ren, Ren.inv, ρ.gf]

theorem Cap.ren_ren_inv (ρ ν : Ren) : ∀ w : Cap, (w.ren ρ.inv ν.inv).ren ρ ν = w
  | .fut φ => by simp [Cap.ren, Ren.inv, ν.fg]
  | .pvar y => by simp [Cap.ren, Ren.inv, ρ.fg]

theorem Cap.ren_inj (ρ ν : Ren) {w v : Cap} (h : w.ren ρ ν = v.ren ρ ν) : w = v := by
  rw [← Cap.ren_inv_ren ρ ν w, h, Cap.ren_inv_ren]

theorem Cap.ren_inv_eq_iff (ρ ν : Ren) {v w : Cap} : v.ren ρ.inv ν.inv = w ↔ v = w.ren ρ ν := by
  constructor
  · intro h; rw [← h, Cap.ren_ren_inv]
  · intro h; rw [h, Cap.ren_inv_ren]

def Actual.ren (ρ ν : Ren) : Actual → Actual
  | .tm t => .tm (t.ren ρ ν)
  | .cap w => .cap (w.ren ρ ν)

def Action.ren (ρ ν : Ren) : Action → Action
  | .send k t => .send (k.ren ρ ν) (t.ren ρ ν)
  | .recv k x => .recv (k.ren ρ ν) (ρ.f x)
  | .unify t₁ t₂ => .unify (t₁.ren ρ ν) (t₂.ren ρ ν)
  | .bind w t => .bind (w.ren ρ ν) (t.ren ρ ν)
  | .wait k x => .wait (k.ren ρ ν) (ρ.f x)
  | .call q es => .call q (es.map (Actual.ren ρ ν))
  | .spawn q es => .spawn q (es.map (Actual.ren ρ ν))
  | .once p ū => .once p (ū.map (Term.ren ρ ν))
  | .all kd d t p ū => .all kd (d.ren ρ ν) (t.ren ρ ν) p (ū.map (Term.ren ρ ν))
  | .sendc k t ws => .sendc (k.ren ρ ν) (t.ren ρ ν) (ws.map (Cap.ren ρ ν))
  | .group w q es => .group (w.ren ρ ν) q (es.map (Actual.ren ρ ν))

/-- `P` with every variable renamed by `ρ` and every name by `ν`, binders
included. Types and the instances recorded at calls are not touched. -/
def Proc.ren (ρ ν : Ren) : Proc → Proc
  | .nil => .nil
  | .act a P => .act (a.ren ρ ν) (P.ren ρ ν)
  | .ite p ū P Q => .ite p (ū.map (Term.ren ρ ν)) (P.ren ρ ν) (Q.ren ρ ν)
  | .par P Q => .par (P.ren ρ ν) (Q.ren ρ ν)
  | .newc c τ κ P => .newc (ν.f c) τ κ (P.ren ρ ν)
  | .newf φ τ P => .newf (ν.f φ) τ (P.ren ρ ν)
  | .ex x τ P => .ex (ρ.f x) τ (P.ren ρ ν)
  | .recvc k x ys P => .recvc (k.ren ρ ν) (ρ.f x) (ys.map ρ.f) (P.ren ρ ν)
  | .on k x ys P Q => .on (k.ren ρ ν) (ρ.f x) (ys.map ρ.f) (P.ren ρ ν) (Q.ren ρ ν)
  | .newce c cp cm τ κ P => .newce (ν.f c) (ν.f cp) (ν.f cm) τ κ (P.ren ρ ν)

/-- `G` with every variable renamed by `ρ` and every name by `ν`. -/
def Goal.ren (ρ ν : Ren) : Goal → Goal
  | .nil => .nil
  | .unify t₁ t₂ G => .unify (t₁.ren ρ ν) (t₂.ren ρ ν) (G.ren ρ ν)
  | .call p ū G => .call p (ū.map (Term.ren ρ ν)) (G.ren ρ ν)
  | .ex x τ G => .ex (ρ.f x) τ (G.ren ρ ν)
  | .neg p ū G => .neg p (ū.map (Term.ren ρ ν)) (G.ren ρ ν)
  | .agg k d zs p ū G =>
      .agg k (d.ren ρ ν) (zs.map fun z => (ρ.f z.1, z.2)) p (ū.map (Term.ren ρ ν)) (G.ren ρ ν)

theorem Proc.seq_ren (ρ ν : Ren) : ∀ {P : Proc}, P.Seq → (P.ren ρ ν).Seq
  | .nil, _ => trivial
  | .act _ P, h => Proc.seq_ren ρ ν (P := P) h
  | .ite _ _ P Q, h => ⟨Proc.seq_ren ρ ν (P := P) h.1, Proc.seq_ren ρ ν (P := Q) h.2⟩
  | .par _ _, h => h.elim
  | .newc _ _ _ P, h => Proc.seq_ren ρ ν (P := P) h
  | .newf _ _ P, h => Proc.seq_ren ρ ν (P := P) h
  | .ex _ _ P, h => Proc.seq_ren ρ ν (P := P) h
  | .recvc _ _ _ P, h => Proc.seq_ren ρ ν (P := P) h
  | .on _ _ _ P Q, h => ⟨Proc.seq_ren ρ ν (P := P) h.1, Proc.seq_ren ρ ν (P := Q) h.2⟩
  | .newce _ _ _ _ _ P, h => Proc.seq_ren ρ ν (P := P) h

/-! ### Renaming of contexts

A context is renamed by composing it with the inverse renaming, so that the
renamed variable has the type and mode of the original one. -/

def Ctx.ren (ρ : Ren) (Γ : Ctx) : Ctx := fun y => Γ (ρ.g y)
def NCtx.ren (ν : Ren) (Δ : NCtx) : NCtx := fun n => Δ (ν.g n)
def PCtx.ren (ρ ν : Ren) (Pi : PCtx) : PCtx := fun w => Pi (w.ren ρ.inv ν.inv)
def VSet.ren (ρ : Ren) (O : VSet) : VSet := fun y => O (ρ.g y)

section CtxLemmas

variable (ρ ν : Ren)

@[simp] theorem Ctx.ren_empty : Ctx.empty.ren ρ = Ctx.empty := rfl
@[simp] theorem NCtx.ren_empty : NCtx.empty.ren ν = NCtx.empty := rfl
@[simp] theorem PCtx.ren_empty : PCtx.empty.ren ρ ν = PCtx.empty := rfl

theorem Ctx.ren_apply (Γ : Ctx) (x : Var) : Γ.ren ρ (ρ.f x) = Γ x := by
  simp [Ctx.ren, ρ.gf]

theorem NCtx.ren_apply (Δ : NCtx) (n : Name) : Δ.ren ν (ν.f n) = Δ n := by
  simp [NCtx.ren, ν.gf]

theorem PCtx.ren_apply (Pi : PCtx) (w : Cap) : Pi.ren ρ ν (w.ren ρ ν) = Pi w := by
  simp [PCtx.ren, Cap.ren_inv_ren]

theorem Ctx.ren_ext (Γ : Ctx) (x : Var) (τ : Ty) (m : Mode) :
    (Γ.ext x τ m).ren ρ = (Γ.ren ρ).ext (ρ.f x) τ m := by
  funext y
  simp only [Ctx.ren, Ctx.ext, ρ.g_eq_iff]

theorem NCtx.ren_ext (Δ : NCtx) (n : Name) (τ : Ty) :
    (Δ.ext n τ).ren ν = (Δ.ren ν).ext (ν.f n) τ := by
  funext k
  simp only [NCtx.ren, NCtx.ext, ν.g_eq_iff]

theorem Ctx.isG_ren (Γ : Ctx) (y : Var) : (Γ.ren ρ).isG y = Γ.isG (ρ.g y) := rfl

theorem Ctx.isG_ren_f (Γ : Ctx) (x : Var) : (Γ.ren ρ).isG (ρ.f x) = Γ.isG x := by
  rw [Ctx.isG_ren, ρ.gf]

theorem Ctx.gr_ren {Γ : Ctx} {t : Term} : (Γ.ren ρ).gr (t.ren ρ ν) ↔ Γ.gr t := by
  unfold Ctx.gr
  rw [Term.vars_ren]
  constructor
  · intro h x hx
    rw [← Ctx.isG_ren_f ρ Γ x]
    exact h (ρ.f x) (List.mem_map.mpr ⟨x, hx, rfl⟩)
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    rw [Ctx.isG_ren_f]
    exact h x hx

theorem Ctx.grB_ren (Γ : Ctx) (t : Term) : (Γ.ren ρ).grB (t.ren ρ ν) = Γ.grB t := by
  unfold Ctx.grB
  rw [Term.vars_ren, List.all_map]
  congr 1
  funext x
  exact Ctx.isG_ren_f ρ Γ x

theorem Ctx.ren_extL : ∀ (Γ : Ctx) (zs : List (Var × Ty)),
    (Γ.extL zs).ren ρ = (Γ.ren ρ).extL (zs.map fun z => (ρ.f z.1, z.2))
  | _, [] => rfl
  | Γ, z :: zs => by
    show ((Γ.ext z.1 z.2 .u).extL zs).ren ρ = ((Γ.ren ρ).ext (ρ.f z.1) z.2 .u).extL _
    rw [Ctx.ren_extL (Γ.ext z.1 z.2 .u) zs, Ctx.ren_ext]

theorem Ctx.ren_mark (Γ : Ctx) (xs : List Var) :
    (Γ.mark xs).ren ρ = (Γ.ren ρ).mark (xs.map ρ.f) := by
  funext y
  simp only [Ctx.ren, Ctx.mark, ρ.mem_map_iff]

theorem Ctx.ren_markEq (Γ : Ctx) (t₁ t₂ : Term) :
    (Γ.markEq t₁ t₂).ren ρ = (Γ.ren ρ).markEq (t₁.ren ρ ν) (t₂.ren ρ ν) := by
  unfold Ctx.markEq
  rw [Ctx.grB_ren, Ctx.grB_ren, Term.vars_ren, Term.vars_ren, ← List.map_append]
  by_cases hc : (Γ.grB t₁ || Γ.grB t₂) = true
  · rw [ite_eq_left hc, ite_eq_left hc]
    exact Ctx.ren_mark ρ Γ _
  · rw [ite_eq_right hc, ite_eq_right hc]

theorem Ctx.AllU.ren {Γ : Ctx} (h : Γ.AllU) : (Γ.ren ρ).AllU :=
  fun x τ m hx => h (ρ.g x) τ m hx

theorem PCtx.ren_erase (Pi : PCtx) (w : Cap) :
    (Pi.erase w).ren ρ ν = (Pi.ren ρ ν).erase (w.ren ρ ν) := by
  funext v
  simp only [PCtx.ren, PCtx.erase, Cap.ren_inv_eq_iff]

theorem PCtx.ren_eraseL (Pi : PCtx) (ws : List Cap) :
    (Pi.eraseL ws).ren ρ ν = (Pi.ren ρ ν).eraseL (ws.map (Cap.ren ρ ν)) := by
  funext v
  simp only [PCtx.ren, PCtx.eraseL]
  have : (v.ren ρ.inv ν.inv ∈ ws) ↔ (v ∈ ws.map (Cap.ren ρ ν)) := by
    constructor
    · intro h
      exact List.mem_map.mpr ⟨_, h, Cap.ren_ren_inv ρ ν v⟩
    · intro h
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
      rw [Cap.ren_inv_ren]; exact hw
  by_cases h : v ∈ ws.map (Cap.ren ρ ν)
  · rw [ite_eq_left (this.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (this.mp h')), ite_eq_right h]

theorem PCtx.ren_ins (Pi : PCtx) (w : Cap) (τ : Ty) :
    (Pi.ins w τ).ren ρ ν = (Pi.ren ρ ν).ins (w.ren ρ ν) τ := by
  funext v
  simp only [PCtx.ren, PCtx.ins, Cap.ren_inv_eq_iff]

theorem PCtx.ren_insL (Pi : PCtx) : ∀ L : List (Cap × Ty),
    (Pi.insL L).ren ρ ν = (Pi.ren ρ ν).insL (L.map fun p => (p.1.ren ρ ν, p.2))
  | [] => rfl
  | (w, τ) :: L => by
    show ((Pi.insL L).ins w τ).ren ρ ν = ((Pi.ren ρ ν).insL _).ins (w.ren ρ ν) τ
    rw [PCtx.ren_ins, PCtx.ren_insL Pi L]

/-- v0.13: the capabilities a receive binds, renamed. -/
theorem zip_pvar_ren : ∀ (ys : List Var) (σs : List Ty),
    ((ys.map Cap.pvar).zip σs).map (fun p => (p.1.ren ρ ν, p.2)) =
      ((ys.map ρ.f).map Cap.pvar).zip σs
  | [], _ => rfl
  | _ :: _, [] => rfl
  | y :: ys, σ :: σs => by
    have ih := zip_pvar_ren ys σs
    simp only [List.map_cons, List.zip_cons_cons] at ih ⊢
    rw [ih]
    rfl

theorem PCtx.Split.ren {Pi Pi₁ Pi₂ : PCtx} (h : Pi.Split Pi₁ Pi₂) :
    (Pi.ren ρ ν).Split (Pi₁.ren ρ ν) (Pi₂.ren ρ ν) :=
  fun w => h (w.ren ρ.inv ν.inv)

theorem VSet.ren_or (O : VSet) (x : Var) :
    VSet.ren ρ (fun y => O y ∨ y = x) = (fun y => O.ren ρ y ∨ y = ρ.f x) := by
  funext y
  simp only [VSet.ren, ρ.g_eq_iff]

end CtxLemmas

/-! ### Terms and queries -/

section Judgments

variable {D : Decls} (ρ ν : Ren)

/-- If `Γ;Δ ⊢ t : τ` then `Γρ;Δν ⊢ tρν : τ`. -/
theorem HasTy.ren {Δ : NCtx} {Γ : Ctx} {t : Term} {τ : Ty} (h : HasTy D Δ Γ t τ) :
    HasTy D (Δ.ren ν) (Γ.ren ρ) (t.ren ρ ν) τ := by
  induction h with
  | @var Γ x τ m hx => exact .var (m := m) (by rw [Ctx.ren_apply]; exact hx)
  | const h => exact .const h
  | @con Γ g args τs δ targs hs hl _ ih =>
    simp only [Term.ren]
    rw [Term.renL_eq_map]
    refine .con hs (by simpa using hl) (fun p hp => ?_)
    rw [List.zip_map_left] at hp
    obtain ⟨⟨t₀, τ₀⟩, hp₀, rfl⟩ := List.mem_map.mp hp
    exact ih _ hp₀
  | chan h => exact .chan (by rw [NCtx.ren_apply]; exact h)
  | fut h => exact .fut (by rw [NCtx.ren_apply]; exact h)
  | sndEnd h => exact .sndEnd (by rw [NCtx.ren_apply]; exact h)
  | rcvEnd h => exact .rcvEnd (by rw [NCtx.ren_apply]; exact h)
  | @set Γ vs τ _ hnf ih =>
    simp only [Term.ren]
    rw [Term.renL_eq_map]
    refine .set (fun v hv => ?_) hnf
    obtain ⟨v₀, hv₀, rfl⟩ := List.mem_map.mp hv
    exact ih v₀ hv₀

theorem qOuts_ren : ∀ (sig : List (IO × Ty)) (ū : List Term),
    qOuts sig (ū.map (Term.ren ρ ν)) = (qOuts sig ū).map (Term.ren ρ ν)
  | [], _ => rfl
  | (m, τ) :: sig, [] => by cases m <;> rfl
  | (m, τ) :: sig, u :: ū => by
    cases m
    · exact qOuts_ren sig ū
    · show _ :: _ = _ :: _
      rw [qOuts_ren sig ū]

theorem QArgs.ren {Δ : NCtx} {Γ : Ctx} {sig : List (IO × Ty)} {ū : List Term}
    (h : QArgs D Δ Γ sig ū) : QArgs D (Δ.ren ν) (Γ.ren ρ) sig (ū.map (Term.ren ρ ν)) := by
  induction h with
  | nil => exact .nil
  | cons ht hg _ ih => exact .cons (ht.ren ρ ν) (fun hm => (Ctx.gr_ren ρ ν).mpr (hg hm)) ih

/-- If `Γ;Δ ⊢q p(ū) ⇒ Γ₁` then `Γρ;Δν ⊢q p(ūρν) ⇒ Γ₁ρ`. -/
theorem Query.ren {Δ : NCtx} {Γ Γ₁ : Ctx} {p : PredSym} {ū : List Term}
    (h : Query D Δ Γ p ū Γ₁) :
    Query D (Δ.ren ν) (Γ.ren ρ) p (ū.map (Term.ren ρ ν)) (Γ₁.ren ρ) := by
  obtain ⟨sig, hs, ha, rfl⟩ := h
  refine ⟨sig, hs, ha.ren ρ ν, ?_⟩
  rw [qOuts_ren, Term.varsL_map_ren, Ctx.ren_mark]

/-- If `O;Γ;Δ ⊢ₚ G` then `Oρ;Γρ;Δν ⊢ₚ Gρν`. -/
theorem PTyped.ren {Δ : NCtx} {O : VSet} {Γ : Ctx} {G : Goal} (h : PTyped D Δ O Γ G) :
    PTyped D (Δ.ren ν) (O.ren ρ) (Γ.ren ρ) (G.ren ρ ν) := by
  induction h with
  | nil ho => exact .nil (fun x hx => ho (ρ.g x) hx)
  | unify h₁ h₂ _ ih =>
    refine .unify (h₁.ren ρ ν) (h₂.ren ρ ν) ?_
    rw [← Ctx.ren_markEq]
    exact ih
  | call hq _ ih => exact .call (hq.ren ρ ν) ih
  | @ex O Γ x τ G hx _ ih =>
    refine .ex (by rw [Ctx.ren_apply]; exact hx) ?_
    rw [← Ctx.ren_ext, ← VSet.ren_or]
    exact ih
  | neg hq hgr _ ih =>
    refine .neg (hq.ren ρ ν) (fun u hu => ?_) ih
    obtain ⟨u₀, hu₀, rfl⟩ := List.mem_map.mp hu
    exact (Ctx.gr_ren ρ ν).mpr (hgr u₀ hu₀)
  | @agg O Γ Γ₁ k d zs p ū G τ hz hnd hq hgr hgz hres hd _ ih =>
    have hfst : (zs.map fun z => (ρ.f z.1, z.2)).map Prod.fst = (zs.map Prod.fst).map ρ.f := by
      rw [List.map_map, List.map_map]; rfl
    have hsnd : (zs.map fun z => (ρ.f z.1, z.2)).map Prod.snd = zs.map Prod.snd := by
      rw [List.map_map]; rfl
    have hq' := hq.ren ρ ν
    rw [Ctx.ren_extL] at hq'
    refine .agg (fun z hz' => ?_) (by rw [hfst]; exact List.Pairwise.map ρ.f (fun _ _ hab e => hab (ρ.f_inj e)) hnd) hq'
      (fun x hx hn => ?_) (fun z hz' => ?_) (by rw [hsnd]; exact hres) (hd.ren ρ ν) ?_
    · obtain ⟨z₀, hz₀, rfl⟩ := List.mem_map.mp hz'
      rw [Ctx.ren_apply]; exact hz z₀ hz₀
    · rw [Term.varsL_map_ren] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      rw [Ctx.isG_ren_f]
      exact hgr y hy (fun hyz => hn (by rw [hfst]; exact List.mem_map_of_mem hyz))
    · obtain ⟨z₀, hz₀, rfl⟩ := List.mem_map.mp hz'
      rw [Ctx.isG_ren_f]; exact hgz z₀ hz₀
    · rw [Term.vars_ren, ← Ctx.ren_mark]; exact ih

/-! ### Processes -/

theorem PArgs.ren {Δ : NCtx} {Γ : Ctx} {sig : List ParamTy} {es : List Actual}
    (h : PArgs D Δ Γ sig es) : PArgs D (Δ.ren ν) (Γ.ren ρ) sig (es.map (Actual.ren ρ ν)) := by
  induction h with
  | nil => exact .nil
  | val ht hg _ ih => exact .val (ht.ren ρ ν) (fun hm => (Ctx.gr_ren ρ ν).mpr (hg hm)) ih
  | prom _ ih => exact .prom ih

theorem pOuts_ren : ∀ (sig : List ParamTy) (es : List Actual),
    pOuts sig (es.map (Actual.ren ρ ν)) = (pOuts sig es).map (Term.ren ρ ν)
  | [], _ => rfl
  | ρ' :: sig, [] => by cases ρ' with
    | val m τ => cases m <;> rfl
    | prom τ => rfl
  | .val .out τ :: sig, .tm t :: es => by
    show _ :: _ = _ :: _
    rw [pOuts_ren sig es]
  | .val .out τ :: sig, .cap w :: es => pOuts_ren sig es
  | .val .inp τ :: sig, .tm t :: es => pOuts_ren sig es
  | .val .inp τ :: sig, .cap w :: es => pOuts_ren sig es
  | .prom τ :: sig, .tm t :: es => pOuts_ren sig es
  | .prom τ :: sig, .cap w :: es => pOuts_ren sig es

theorem pCaps_ren : ∀ (sig : List ParamTy) (es : List Actual),
    pCaps sig (es.map (Actual.ren ρ ν)) = (pCaps sig es).map (fun p => (p.1.ren ρ ν, p.2))
  | [], _ => rfl
  | ρ' :: sig, [] => by cases ρ' <;> rfl
  | .prom τ :: sig, .cap w :: es => by
    show _ :: _ = _ :: _
    rw [pCaps_ren sig es]
  | .prom τ :: sig, .tm t :: es => pCaps_ren sig es
  | .val m τ :: sig, .tm t :: es => pCaps_ren sig es
  | .val m τ :: sig, .cap w :: es => pCaps_ren sig es

theorem pCaps_ren_fst (sig : List ParamTy) (es : List Actual) :
    (pCaps sig (es.map (Actual.ren ρ ν))).map Prod.fst =
      ((pCaps sig es).map Prod.fst).map (Cap.ren ρ ν) := by
  rw [pCaps_ren, List.map_map, List.map_map]
  all_goals rfl

theorem nodup_map_capRen {ws : List Cap} (h : ws.Nodup) : (ws.map (Cap.ren ρ ν)).Nodup :=
  List.Pairwise.map (Cap.ren ρ ν) (fun _ _ hne e => hne (Cap.ren_inj ρ ν e)) h

theorem pCaps_ren_mem {Pi : PCtx} {sig : List ParamTy} {es : List Actual}
    (hcaps : ∀ w τ, (w, τ) ∈ pCaps sig es → Pi w = some τ) :
    ∀ w τ, (w, τ) ∈ pCaps sig (es.map (Actual.ren ρ ν)) → Pi.ren ρ ν w = some τ := by
  intro w τ hm
  rw [pCaps_ren] at hm
  obtain ⟨⟨w₀, τ₀⟩, hm₀, e⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  rw [PCtx.ren_apply]
  exact hcaps w₀ τ₀ hm₀

/-- **Typing is invariant under renaming.** If `O;Γ;Δ;Π ⊢ P` then
`Oρ;Γρ;Δν;Πρν ⊢ Pρν`, for bijections `ρ` of the variables and `ν` of the
names applied to every occurrence, binders included. -/
theorem Typed.ren {O : VSet} {Γ : Ctx} {Δ : NCtx} {Pi : PCtx} {P : Proc}
    (h : Typed D O Γ Δ Pi P) :
    Typed D (O.ren ρ) (Γ.ren ρ) (Δ.ren ν) (Pi.ren ρ ν) (P.ren ρ ν) := by
  induction h with
  | nil ho hpi =>
    exact .nil (fun x hx => ho (ρ.g x) hx) (fun w => hpi _)
  | send hk gk ht gt _ ih =>
    exact .send (hk.ren ρ ν) ((Ctx.gr_ren ρ ν).mpr gk) (ht.ren ρ ν) ((Ctx.gr_ren ρ ν).mpr gt) ih
  | @recv Γ Δ Pi k x τ P hk gk hx hpx hτm _ ih =>
    refine .recv (hk.ren ρ ν) ((Ctx.gr_ren ρ ν).mpr gk) (by rw [Ctx.ren_apply]; exact hx)
      ((PCtx.ren_apply ρ ν Pi (.pvar x)).trans hpx) hτm ?_
    rw [← Ctx.ren_ext]
    exact ih
  | unify h₁ h₂ _ ih =>
    refine .unify (h₁.ren ρ ν) (h₂.ren ρ ν) ?_
    rw [← Ctx.ren_markEq]
    exact ih
  | @bind Γ Δ Pi w t τ P hw ht gt _ ih =>
    refine .bind ((PCtx.ren_apply ρ ν Pi w).trans hw) (ht.ren ρ ν) ((Ctx.gr_ren ρ ν).mpr gt) ?_
    rw [← PCtx.ren_erase]
    exact ih
  | @wait Γ Δ Pi k x τ P hk gk hx hpx _ ih =>
    refine .wait (hk.ren ρ ν) ((Ctx.gr_ren ρ ν).mpr gk) (by rw [Ctx.ren_apply]; exact hx)
      ((PCtx.ren_apply ρ ν Pi (.pvar x)).trans hpx) ?_
    rw [← Ctx.ren_ext]
    exact ih
  | @call Γ Δ Pi q sig es P hq ha hnd hcaps _ ih =>
    refine .call hq (ha.ren ρ ν) ?_ (pCaps_ren_mem ρ ν hcaps) ?_
    · rw [pCaps_ren_fst]
      exact nodup_map_capRen ρ ν hnd
    · rw [pOuts_ren, Term.varsL_map_ren, pCaps_ren_fst, ← Ctx.ren_mark, ← PCtx.ren_eraseL]
      exact ih
  | @spawn Γ Δ Pi q sig es P hq hin ha hnd hcaps _ ih =>
    refine .spawn hq hin (ha.ren ρ ν) ?_ (pCaps_ren_mem ρ ν hcaps) ?_
    · rw [pCaps_ren_fst]
      exact nodup_map_capRen ρ ν hnd
    · rw [pCaps_ren_fst, ← PCtx.ren_eraseL]
      exact ih
  | once hq _ ih => exact .once (hq.ren ρ ν) ih
  | ite hq _ _ ih₁ ih₂ => exact .ite (hq.ren ρ ν) ih₁ ih₂
  | @all Γ Γ₁ Δ Pi kd d t τ p ū P hq ht gt hd hnf hgpu _ ih =>
    refine .all (hq.ren ρ ν) (ht.ren ρ ν) ((Ctx.gr_ren ρ ν).mpr gt) (hd.ren ρ ν) hnf hgpu ?_
    rw [Term.vars_ren, ← Ctx.ren_mark]
    exact ih
  | par hs _ _ ih₁ ih₂ => exact .par (hs.ren ρ ν) ih₁ ih₂
  | @newc Γ Δ Pi c τ κ P hc _ ih =>
    refine .newc (by rw [NCtx.ren_apply]; exact hc) ?_
    rw [← NCtx.ren_ext]
    exact ih
  | @newf Γ Δ Pi φ τ P hφ hpφ _ ih =>
    refine .newf (by rw [NCtx.ren_apply]; exact hφ)
      ((PCtx.ren_apply ρ ν Pi (.fut φ)).trans hpφ) ?_
    rw [← NCtx.ren_ext]
    have e := PCtx.ren_ins ρ ν Pi (.fut φ) τ
    simp only [Cap.ren] at e
    rw [← e]
    exact ih
  | @ex Γ Δ Pi x τ P hx hpx _ ih =>
    refine .ex (by rw [Ctx.ren_apply]; exact hx) ((PCtx.ren_apply ρ ν Pi (.pvar x)).trans hpx) ?_
    rw [← Ctx.ren_ext]
    exact ih
  | @sendc Γ Δ Pi k t τ σs ws P hk gk ht gt hnd hlen hcaps _ ih =>
    refine .sendc (hk.imp (·.ren ρ ν) (·.ren ρ ν)) ((Ctx.gr_ren ρ ν).mpr gk) (ht.ren ρ ν)
      ((Ctx.gr_ren ρ ν).mpr gt) (nodup_map_capRen ρ ν hnd) (by rw [List.length_map]; exact hlen)
      ?_ ?_
    · intro w σ hm
      rw [List.zip_map_left] at hm
      obtain ⟨⟨w₀, σ₀⟩, hm₀, e⟩ := List.mem_map.mp hm
      simp only [Prod.map, Prod.mk.injEq, id] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [PCtx.ren_apply]
      exact hcaps w₀ σ₀ hm₀
    · rw [← PCtx.ren_eraseL]
      exact ih
  | @recvc Γ Δ Pi k x ys τ σs P hk gk hx hpx hys hnd hlen hτm _ ih =>
    refine .recvc (hk.imp (·.ren ρ ν) (·.ren ρ ν)) ((Ctx.gr_ren ρ ν).mpr gk)
      (by rw [Ctx.ren_apply]; exact hx) ((PCtx.ren_apply ρ ν Pi (.pvar x)).trans hpx) ?_
      (List.Pairwise.map ρ.f (fun _ _ hab e => hab (ρ.f_inj e)) hnd)
      (by rw [List.length_map]; exact hlen) hτm ?_
    · intro y hy
      obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.mp hy
      exact ⟨by rw [Ctx.ren_apply]; exact (hys y₀ hy₀).1,
        (PCtx.ren_apply ρ ν Pi (.pvar y₀)).trans (hys y₀ hy₀).2⟩
    · rw [← zip_pvar_ren, ← PCtx.ren_insL, ← Ctx.ren_ext]
      exact ih
  | @on Γ Δ Pi k x ys τ σs P Q hk gk hx hpx hys hnd hlen hτm _ _ ih₁ ih₂ =>
    refine .on (hk.imp (·.ren ρ ν) (·.ren ρ ν)) ((Ctx.gr_ren ρ ν).mpr gk)
      (by rw [Ctx.ren_apply]; exact hx) ((PCtx.ren_apply ρ ν Pi (.pvar x)).trans hpx) ?_
      (List.Pairwise.map ρ.f (fun _ _ hab e => hab (ρ.f_inj e)) hnd)
      (by rw [List.length_map]; exact hlen) hτm ?_ ih₂
    · intro y hy
      obtain ⟨y₀, hy₀, rfl⟩ := List.mem_map.mp hy
      exact ⟨by rw [Ctx.ren_apply]; exact (hys y₀ hy₀).1,
        (PCtx.ren_apply ρ ν Pi (.pvar y₀)).trans (hys y₀ hy₀).2⟩
    · rw [← zip_pvar_ren, ← PCtx.ren_insL, ← Ctx.ren_ext]
      exact ih₁
  | @group Γ Δ Pi w q sig es P hq hin ha hnd hcaps hw hpw _ ih =>
    refine .group hq hin (ha.ren ρ ν) ?_ (pCaps_ren_mem ρ ν hcaps) ?_
      ((PCtx.ren_apply ρ ν Pi w).trans hpw) ?_
    · rw [pCaps_ren_fst]
      exact nodup_map_capRen ρ ν hnd
    · rw [pCaps_ren_fst]
      intro hm
      obtain ⟨w₀, hw₀, e⟩ := List.mem_map.mp hm
      rw [Cap.ren_inj ρ ν e] at hw₀
      exact hw hw₀
    · have e := PCtx.ren_eraseL ρ ν Pi (w :: (pCaps sig es).map Prod.fst)
      rw [List.map_cons] at e
      rw [pCaps_ren_fst, ← e]
      exact ih
  | @newce Γ Δ Pi c cp cm μ κ P hc hcp hcm h₁ h₂ h₃ _ ih =>
    refine .newce (by rw [NCtx.ren_apply]; exact hc) (by rw [NCtx.ren_apply]; exact hcp)
      (by rw [NCtx.ren_apply]; exact hcm) (fun e => h₁ (ν.f_inj e)) (fun e => h₂ (ν.f_inj e))
      (fun e => h₃ (ν.f_inj e)) ?_
    rw [← NCtx.ren_ext, ← NCtx.ren_ext, ← NCtx.ren_ext]
    exact ih

end Judgments

/-! ### Variants of clauses (§1.7) -/

section Clauses

variable {D : Decls} (ρ ν : Ren)

theorem qparamCtx_ren : ∀ (sig : List (IO × Ty)) (ys : List Var),
    qparamCtx sig (ys.map ρ.f) = (qparamCtx sig ys).ren ρ
  | [], _ => rfl
  | (m, τ) :: sig, [] => rfl
  | (m, τ) :: sig, y :: ys => by
    show (qparamCtx sig (ys.map ρ.f)).ext (ρ.f y) τ _ = ((qparamCtx sig ys).ext y τ _).ren ρ
    rw [qparamCtx_ren sig ys, Ctx.ren_ext]

theorem qparamObl_ren : ∀ (sig : List (IO × Ty)) (ys : List Var),
    qparamObl sig (ys.map ρ.f) = (qparamObl sig ys).ren ρ
  | [], _ => rfl
  | (m, τ) :: sig, [] => by cases m <;> rfl
  | (m, τ) :: sig, y :: ys => by
    cases m
    · exact qparamObl_ren sig ys
    · show (fun x => x = ρ.f y ∨ qparamObl sig (ys.map ρ.f) x) =
        VSet.ren ρ (fun x => x = y ∨ qparamObl sig ys x)
      rw [qparamObl_ren sig ys]
      funext x
      simp only [VSet.ren, ρ.g_eq_iff]

theorem paramCtx_ren : ∀ (sig : List ParamTy) (ys : List Var),
    paramCtx sig (ys.map ρ.f) = (paramCtx sig ys).ren ρ
  | [], _ => rfl
  | ρ' :: sig, [] => by cases ρ' <;> rfl
  | .val m τ :: sig, y :: ys => by
    show (paramCtx sig (ys.map ρ.f)).ext (ρ.f y) τ _ = ((paramCtx sig ys).ext y τ _).ren ρ
    rw [paramCtx_ren sig ys, Ctx.ren_ext]
  | .prom τ :: sig, y :: ys => paramCtx_ren sig ys

theorem paramObl_ren : ∀ (sig : List ParamTy) (ys : List Var),
    paramObl sig (ys.map ρ.f) = (paramObl sig ys).ren ρ
  | [], _ => rfl
  | ρ' :: sig, [] => by
    cases ρ' with
    | val m τ => cases m <;> rfl
    | prom τ => rfl
  | .val .out τ :: sig, y :: ys => by
    show (fun x => x = ρ.f y ∨ paramObl sig (ys.map ρ.f) x) =
      VSet.ren ρ (fun x => x = y ∨ paramObl sig ys x)
    rw [paramObl_ren sig ys]
    funext x
    simp only [VSet.ren, ρ.g_eq_iff]
  | .val .inp τ :: sig, y :: ys => paramObl_ren sig ys
  | .prom τ :: sig, y :: ys => paramObl_ren sig ys

theorem paramProm_ren : ∀ (sig : List ParamTy) (ys : List Var),
    paramProm sig (ys.map ρ.f) = (paramProm sig ys).ren ρ ν
  | [], _ => rfl
  | ρ' :: sig, [] => by cases ρ' <;> rfl
  | .val m τ :: sig, y :: ys => paramProm_ren sig ys
  | .prom τ :: sig, y :: ys => by
    show (paramProm sig (ys.map ρ.f)).ins (.pvar (ρ.f y)) τ = ((paramProm sig ys).ins (.pvar y) τ).ren ρ ν
    rw [paramProm_ren sig ys, PCtx.ren_ins]
    all_goals rfl

/-- **A variant of a well-typed pure clause is well-typed**: the clause with
its variables renamed by any bijection. (A pure clause is typed under the
empty name context, so the renaming of names does not matter.) -/
theorem PureClauseOk.ren {sig : List (IO × Ty)} {ys : List Var} {G : Goal}
    (h : PureClauseOk D sig ys G) : PureClauseOk D sig (ys.map ρ.f) (G.ren ρ ν) where
  arity := by rw [List.length_map]; exact h.arity
  linear := ρ.nodup_map h.linear
  typed := by
    rw [qparamCtx_ren, qparamObl_ren]
    exact h.typed.ren ρ ν

/-- **A variant of a well-typed procedure clause is well-typed**: the clause
with its variables renamed by any bijection, and the names bound in it by a
bijection that leaves the names of `Ext` alone (which the body sees free). -/
theorem ProcClauseOk.ren (hν : D.ext.ren ν = D.ext) {sig : List ParamTy} {ys : List Var}
    {B : Proc} (h : ProcClauseOk D sig ys B) : ProcClauseOk D sig (ys.map ρ.f) (B.ren ρ ν) where
  arity := by rw [List.length_map]; exact h.arity
  linear := ρ.nodup_map h.linear
  seq := Proc.seq_ren ρ ν h.seq
  typed := by
    rw [paramCtx_ren, paramObl_ren, paramProm_ren ρ ν]
    have := h.typed.ren ρ ν
    rwa [hν] at this

end Clauses

/-! ### The standing hypotheses on the clauses as written -/

/-- The variants that R-PROC and S-CALL take are **variants of the clauses**
of the program in the sense of §1.7: a clause as written, with its variables
renamed by a bijection and its names by a bijection that leaves the names of
`Ext` alone, at the instance recorded at the call, which is an instance
substitution. `cls p` lists the clauses of the `pred` or `table` symbol `p`
(for a table, its row clauses); `D.procClause` gives the clause of each
procedure. A list of variants for `p` is declared: it is only ever taken for
a declared symbol. -/
structure Program.VariantsOf (P : Program) (cls : Sym → List (List Var × Goal)) : Prop where
  pred : ∀ p cs, P.predVariants p cs →
    (∃ sig₀, P.D.predSig p.sym = some sig₀) ∧ InstSubst P.D p.inst ∧
    ∀ c, c ∈ cs → ∃ c₀, c₀ ∈ cls p.sym ∧ ∃ ρ ν : Ren,
      c = (c₀.1.map ρ.f, (c₀.2.ren ρ ν).tsubst p.inst)
  proc : ∀ q ys B, P.procVariant q ys B → InstSubst P.D q.inst ∧ q.inst.NoMsg ∧
    ∃ ys₀ B₀, P.D.procClause q.sym = some (ys₀, B₀) ∧ ∃ ρ ν : Ren, P.D.ext.ren ν = P.D.ext ∧
      ys = ys₀.map ρ.f ∧ B = (B₀.ren ρ ν).tsubst q.inst

/-- The clauses as written are well-typed with the parameters of their
signatures (§2.4, §2.5): every clause of a declared `pred` or `table` symbol,
and the clause of every procedure. -/
structure Program.ClausesOk (P : Program) (cls : Sym → List (List Var × Goal)) : Prop where
  pred : ∀ p sig₀, P.D.predSig p = some sig₀ → ∀ c, c ∈ cls p → PureClauseOk P.D sig₀ c.1 c.2
  proc : ∀ q ys B, P.D.procClause q = some (ys, B) →
    ∃ sig₀, P.D.procSig q = some sig₀ ∧ ProcClauseOk P.D sig₀ ys B

/-- The standing hypotheses of §4 as the specification states them: on the
clauses as written, with the variants taken by the rules being variants of
them. `DataWF` and `ExtClosed` are the well-formedness of the declarations
(§1.9). Compared with `Program.Ok`, "every variant is well-typed" is no
longer assumed: it is `Program.OkC.ok`. -/
structure Program.OkC (P : Program) (cls : Sym → List (List Var × Goal)) : Prop where
  extCh : ∀ c σ, P.D.ext c = some σ → ∃ τ, σ = .ch τ
  extFin : ∃ l : List Name, ∀ c, P.D.ext c ≠ none → c ∈ l
  dataWF : P.D.DataWF
  extClosed : P.D.ExtClosed
  clauses : P.ClausesOk cls
  variants : P.VariantsOf cls
  bulkTyped : ∀ p sig ā, HasPredSig P.D (.user p) sig → P.bulkExt p.sym ā →
    TyL P.D NCtx.empty Ctx.empty ā (sig.map Prod.snd)
  builtins : BuiltinsOk P
  aggTyped : P.AggTyped

/-- **A variant of a well-typed clause is well-typed** (§1.7, §4): the
standing hypotheses on the clauses as written give those on every variant
that the rules take. By the renaming lemma (`PureClauseOk.ren`,
`ProcClauseOk.ren`) and Lemma 10(a) (`PureClauseOk.inst`,
`ProcClauseOk.inst`). -/
theorem Program.OkC.ok {P : Program} {cls : Sym → List (List Var × Goal)} (h : P.OkC cls) :
    P.Ok where
  extCh := h.extCh
  extFin := h.extFin
  pureOk := by
    intro p cs hp
    obtain ⟨⟨sig₀, hs⟩, hi, hcs⟩ := h.variants.pred p cs hp
    refine ⟨Schema.inst sig₀ p.inst, ⟨sig₀, hs, hi, rfl⟩, fun c hc => ?_⟩
    obtain ⟨c₀, hc₀, ρ, ν, rfl⟩ := hcs c hc
    exact ((h.clauses.pred p.sym sig₀ hs c₀ hc₀).ren ρ ν).inst h.dataWF hi
  procOk := by
    intro q ys B hq
    obtain ⟨hi, hm, ys₀, B₀, hcl, ρ, ν, hν, rfl, rfl⟩ := h.variants.proc q ys B hq
    obtain ⟨sig₀, hs, hok⟩ := h.clauses.proc q.sym ys₀ B₀ hcl
    exact ⟨sig₀.map (ParamTy.isubst q.inst), ⟨sig₀, hs, hi, rfl⟩,
      (hok.ren ρ ν hν).inst h.dataWF h.extClosed hi hm⟩
  bulkTyped := h.bulkTyped
  builtins := h.builtins
  aggTyped := h.aggTyped

/-- **Theorem 1 (Preservation)** under the standing hypotheses on the clauses
as written. -/
theorem theorem1_clauses {P : Program} {cls : Sym → List (List Var × Goal)} (hP : P.OkC cls)
    {Δ : NCtx} {S : State} {ℓ : Label} {o : Option State} (hwt : WT P Δ S)
    (hstep : Step P S ℓ o) :
    (o = none ∧ (ℓ = .ok ∨ ℓ = .dead)) ∨ ∃ S' Δ', o = some S' ∧ Δ.Le Δ' ∧ WT P Δ' S' :=
  theorem1' hP.ok hwt hstep

/-- Variants of the clauses at closed instances have closed written types:
the hypothesis `VariantsClosed` of `theorem1_closed` holds. -/
theorem Program.VariantsOf.closed {P : Program} {cls : Sym → List (List Var × Goal)}
    (h : P.VariantsOf cls) : VariantsClosed P := by
  intro q ys B hq hc
  obtain ⟨_, _, ys₀, B₀, _, ρ, ν, _, _, rfl⟩ := h.proc q ys B hq
  exact Proc.tsubst_TClosed hc _

/-- The same for the variants of pure clauses (`PredVariantsClosed`). -/
theorem Program.VariantsOf.predClosed {P : Program} {cls : Sym → List (List Var × Goal)}
    (h : P.VariantsOf cls) : PredVariantsClosed P := by
  intro p cs hp hc c hcm
  obtain ⟨_, _, hcs⟩ := h.pred p cs hp
  obtain ⟨c₀, _, ρ, ν, rfl⟩ := hcs c hcm
  exact Goal.tsubst_TClosed hc _

/-- **Theorem 1** for `Δ ⊢ S` of v0.10.1 under the standing hypotheses on the
clauses as written; its hypothesis `VariantsClosed` is now a consequence. -/
theorem theorem1_closed_clauses {P : Program} {cls : Sym → List (List Var × Goal)}
    (hP : P.OkC cls) {Δ : NCtx} {S : State} {ℓ : Label} {o : Option State} (hwt : WTC P Δ S)
    (hstep : Step P S ℓ o) :
    (o = none ∧ (ℓ = .ok ∨ ℓ = .dead)) ∨ ∃ S' Δ', o = some S' ∧ Δ.Le Δ' ∧ WTC P Δ' S' :=
  theorem1_closed hP.ok hP.dataWF hP.extClosed hP.variants.closed hwt hstep

end StreamLog
