/-
StreamLog v0.11, §3.6 and §4.2: **Lemma 7** (active-domain adequacy), on the definitions
of `LeastModel.lean`.

* `lemma7`: for a predicate `q` reachable from a GPU-eligible `root`,
  `Model P cls Δ q vs ↔ InExt P cls root Δ q vs`, that is
  `lfp(T_root) = M_{Cls,Δ} ∩ { q(vs) | q ∈ Reach(root) }`.
* `lemma7_rows`: the arguments of such an atom are constants of the active domain, each
  of its column's type, although the universes of the column types may contain names.
* `lemma7_world`: membership does not depend on the world `Δ`.
* `inExt_closed`, `inExt_least`: `InExt` is the least set of atoms closed under the
  instances of `T_root` (§3.6: every variable of the clause, parameters included, mapped
  to a constant of the active domain of its type, the call atoms in the set, the test
  atoms in their interpretations, the equations between identical constants). By
  Knaster–Tarski the least closed set of a monotone operator is its least fixpoint, so
  `InExt` is `lfp(T_root)`.
* `bulkTyped_of_ext`: where `bulkExt` is `ext(p)` of eligible predicates, the standing
  hypothesis `bulkTyped` of `Program.OkC` (the rows of `ext(p)` are well-typed) holds.

The proof is the sketch of §4.2: a derivation in the model is followed along the mode
derivation of each clause (§2.4). A variable becomes ground only by an equation with a
ground side, or by a call, whose arguments are active-domain constants of their types by
induction; a test marks nothing. So every `∃` witness is an active-domain constant of
its type. The hypothesis is `Program.ClausesOk` on the clauses as written, one of the
standing hypotheses (`Program.OkC`).
-/
import StreamLog.RegressionBulk

namespace StreamLog

/-! ### The goals of reachable clauses -/

variable {P : Program} {cls : Sym → List (List Var × Goal)} {root : Sym}

/-- What the mode argument needs of a goal: its terms are variables or constants of the
active domain, its calls reach reachable predicates, its built-ins are tests. Every
clause body of a reachable predicate has it, and so has every rest of it. -/
def Good (P : Program) (cls : Sym → List (List Var × Goal)) (root : Sym) (G : Goal) : Prop :=
  (∀ t, G.Terms t → (∃ x, t = .var x) ∨ Adom cls root t) ∧
  (∀ q, G.Calls q → PReach cls root q) ∧
  (∀ b, G.Builtins b → ∃ sch, P.D.builtinSig b = some sch ∧ ∀ e, e ∈ sch → e.1 = .inp) ∧
  G.Positive

theorem clause_good (he : Eligible P cls root) {q : Sym} (hq : PReach cls root q)
    {c : List Var × Goal} (hc : c ∈ cls q) : Good P cls root c.2 := by
  refine ⟨fun t ht => ?_, fun q' hq' => .step hq hc hq', fun b hb => he.tests q hq c hc b hb,
    he.positive q hq c hc⟩
  rcases he.terms q hq c hc t ht with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, q, hq, c, hc, ht⟩

theorem Good.unify {t₁ t₂ : Term} {G : Goal} (h : Good P cls root (.unify t₁ t₂ G)) :
    ((∃ x, t₁ = .var x) ∨ Adom cls root t₁) ∧ ((∃ x, t₂ = .var x) ∨ Adom cls root t₂) ∧
      Good P cls root G :=
  ⟨h.1 t₁ (Or.inl rfl), h.1 t₂ (Or.inr (Or.inl rfl)),
    fun t ht => h.1 t (Or.inr (Or.inr ht)), h.2.1, h.2.2.1, h.2.2.2⟩

theorem Good.ex {x : Var} {τ : Ty} {G : Goal} (h : Good P cls root (.ex x τ G)) :
    Good P cls root G :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem Good.call_user {p : Ref} {ū : List Term} {G : Goal}
    (h : Good P cls root (.call (.user p) ū G)) :
    (∀ u, u ∈ ū → (∃ x, u = .var x) ∨ Adom cls root u) ∧ PReach cls root p.sym ∧
      Good P cls root G :=
  ⟨fun u hu => h.1 u (Or.inl hu), h.2.1 p.sym (Or.inl rfl),
    fun t ht => h.1 t (Or.inr ht), fun q hq => h.2.1 q (Or.inr hq), h.2.2.1, h.2.2.2⟩

theorem Good.call_builtin {b : Sym} {ū : List Term} {G : Goal}
    (h : Good P cls root (.call (.builtin b) ū G)) :
    (∃ sch, P.D.builtinSig b = some sch ∧ ∀ e, e ∈ sch → e.1 = .inp) ∧ Good P cls root G :=
  ⟨h.2.2.1 b (Or.inl rfl), fun t ht => h.1 t (Or.inr ht), h.2.1,
    fun b' hb => h.2.2.1 b' (Or.inr hb), h.2.2.2⟩

/-- The terms, the calls and the built-ins of a goal do not change at another instance. -/
theorem Goal.terms_tsubst (s : Inst) : ∀ (G : Goal) (t : Term), (G.tsubst s).Terms t ↔ G.Terms t
  | .nil, _ => Iff.rfl
  | .unify _ _ G, t => by simp only [Goal.tsubst, Goal.Terms, Goal.terms_tsubst s G t]
  | .call _ _ G, t => by simp only [Goal.tsubst, Goal.Terms, Goal.terms_tsubst s G t]
  | .ex _ _ G, t => by simp only [Goal.tsubst, Goal.Terms, Goal.terms_tsubst s G t]
  | .neg _ _ G, t => by simp only [Goal.tsubst, Goal.Terms, Goal.terms_tsubst s G t]
  | .agg _ _ _ _ _ G, t => by simp only [Goal.tsubst, Goal.Terms, Goal.terms_tsubst s G t]

theorem Goal.calls_tsubst (s : Inst) : ∀ (G : Goal) (q : Sym), (G.tsubst s).Calls q ↔ G.Calls q
  | .nil, _ => Iff.rfl
  | .unify _ _ G, q => by simp only [Goal.tsubst, Goal.Calls, Goal.calls_tsubst s G q]
  | .call (.user _) _ G, q => by
    simp only [Goal.tsubst, PredSym.tsubst, Ref.tsubst, Goal.Calls, Goal.calls_tsubst s G q]
  | .call (.builtin _) _ G, q => by
    simp only [Goal.tsubst, PredSym.tsubst, Goal.Calls, Goal.calls_tsubst s G q]
  | .ex _ _ G, q => by simp only [Goal.tsubst, Goal.Calls, Goal.calls_tsubst s G q]
  | .neg (.user _) _ G, q => by
    simp only [Goal.tsubst, PredSym.tsubst, Ref.tsubst, Goal.Calls, Goal.calls_tsubst s G q]
  | .neg (.builtin _) _ G, q => by
    simp only [Goal.tsubst, PredSym.tsubst, Goal.Calls, Goal.calls_tsubst s G q]
  | .agg _ _ _ (.user _) _ G, q => by
    simp only [Goal.tsubst, PredSym.tsubst, Ref.tsubst, Goal.Calls, Goal.calls_tsubst s G q]
  | .agg _ _ _ (.builtin _) _ G, q => by
    simp only [Goal.tsubst, PredSym.tsubst, Goal.Calls, Goal.calls_tsubst s G q]

theorem Goal.builtins_tsubst (s : Inst) :
    ∀ (G : Goal) (b : Sym), (G.tsubst s).Builtins b ↔ G.Builtins b
  | .nil, _ => Iff.rfl
  | .unify _ _ G, b => by simp only [Goal.tsubst, Goal.Builtins, Goal.builtins_tsubst s G b]
  | .call (.user _) _ G, b => by
    simp only [Goal.tsubst, PredSym.tsubst, Goal.Builtins, Goal.builtins_tsubst s G b]
  | .call (.builtin _) _ G, b => by
    simp only [Goal.tsubst, PredSym.tsubst, Goal.Builtins, Goal.builtins_tsubst s G b]
  | .ex _ _ G, b => by simp only [Goal.tsubst, Goal.Builtins, Goal.builtins_tsubst s G b]
  | .neg (.user _) _ G, b => by
    simp only [Goal.tsubst, PredSym.tsubst, Goal.Builtins, Goal.builtins_tsubst s G b]
  | .neg (.builtin _) _ G, b => by
    simp only [Goal.tsubst, PredSym.tsubst, Goal.Builtins, Goal.builtins_tsubst s G b]
  | .agg _ _ _ (.user _) _ G, b => by
    simp only [Goal.tsubst, PredSym.tsubst, Goal.Builtins, Goal.builtins_tsubst s G b]
  | .agg _ _ _ (.builtin _) _ G, b => by
    simp only [Goal.tsubst, PredSym.tsubst, Goal.Builtins, Goal.builtins_tsubst s G b]

theorem Goal.positive_tsubst (s : Inst) : ∀ G : Goal, G.Positive → (G.tsubst s).Positive
  | .nil, _ => trivial
  | .unify _ _ G, h => Goal.positive_tsubst s G h
  | .call _ _ G, h => Goal.positive_tsubst s G h
  | .ex _ _ G, h => Goal.positive_tsubst s G h
  | .neg _ _ _, h => h.elim
  | .agg _ _ _ _ _ _, h => h.elim

theorem Good.tsubst {G : Goal} (h : Good P cls root G) (s : Inst) :
    Good P cls root (G.tsubst s) :=
  ⟨fun t ht => h.1 t ((Goal.terms_tsubst s G t).1 ht),
    fun q hq => h.2.1 q ((Goal.calls_tsubst s G q).1 hq),
    fun b hb => h.2.2.1 b ((Goal.builtins_tsubst s G b).1 hb),
    Goal.positive_tsubst s G h.2.2.2⟩

/-! ### Signatures, contexts, constants -/

theorem Term.ConstLike.cases : ∀ {t : Term}, t.ConstLike →
    (∃ a, t = .const a) ∨ ∃ g, t = .con g []
  | .const a, _ => .inl ⟨a, rfl⟩
  | .con g [], _ => .inr ⟨g, rfl⟩
  | .var _, h => absurd h (by simp [Term.ConstLike])
  | .con _ (_ :: _), h => absurd h (by simp [Term.ConstLike])
  | .name _, h => absurd h (by simp [Term.ConstLike])
  | .setv _, h => absurd h (by simp [Term.ConstLike])

/-- A constant has its types in every world and every context. -/
theorem HasTy.const_ctx {D : Decls} {Δ Δ' : NCtx} {Γ Γ' : Ctx} {t : Term} {τ : Ty}
    (hc : t.ConstLike) (h : HasTy D Δ Γ t τ) : HasTy D Δ' Γ' t τ := by
  rcases hc.cases with ⟨a, rfl⟩ | ⟨g, rfl⟩
  · cases h with
    | const h => exact .const h
  · cases h with
    | con h hl _ => exact .con h hl (fun p hp => by simp at hp)

theorem HasTy.var_inv {D : Decls} {Δ : NCtx} {Γ : Ctx} {x : Var} {τ : Ty}
    (h : HasTy D Δ Γ (.var x) τ) : ∃ m, Γ x = some (τ, m) := by
  cases h with
  | var h => exact ⟨_, h⟩

/-- The witnesses of `T_root` in one world are those of every world. -/
theorem WAdom.world {Δ Δ' : NCtx} {τ : Ty} {v : Term} (h : WAdom P cls root Δ τ v) :
    WAdom P cls root Δ' τ v := by
  exact ⟨h.1, h.2.const_ctx h.1.1⟩

theorem Ctx.mark_some {Γ : Ctx} {xs : List Var} {x : Var} {τ : Ty} {m : Mode}
    (h : Γ x = some (τ, m)) : ∃ m', Γ.mark xs x = some (τ, m') :=
  ⟨_, Ctx.mark_eq_some.mpr ⟨m, h, rfl⟩⟩

theorem Ctx.markEq_some {Γ : Ctx} {t₁ t₂ : Term} {x : Var} {τ : Ty} {m : Mode}
    (h : Γ x = some (τ, m)) : ∃ m', Γ.markEq t₁ t₂ x = some (τ, m') := by
  unfold Ctx.markEq
  split
  · exact Ctx.mark_some h
  · exact ⟨m, h⟩

/-- With outputs only, `out(ū)` is `ū`. -/
theorem qOuts_allOut : ∀ (sig : List (IO × Ty)) (ū : List Term),
    (∀ e, e ∈ sig → e.1 = .out) → sig.length = ū.length → qOuts sig ū = ū
  | [], [], _, _ => rfl
  | (m, τ) :: sig, u :: ū, h, hl => by
    have hm : m = .out := h (m, τ) List.mem_cons_self
    subst hm
    show u :: qOuts sig ū = u :: ū
    rw [qOuts_allOut sig ū (fun e he => h e (List.mem_cons_of_mem _ he)) (by simpa using hl)]
  | [], _ :: _, _, hl => by simp at hl
  | _ :: _, [], _, hl => by simp at hl

/-- With inputs only, `out(ū)` is empty. -/
theorem qOuts_allInp : ∀ (sig : List (IO × Ty)) (ū : List Term),
    (∀ e, e ∈ sig → e.1 = .inp) → qOuts sig ū = []
  | [], _, _ => rfl
  | (m, τ) :: sig, [], h => by cases m <;> rfl
  | (m, τ) :: sig, u :: ū, h => by
    have hm : m = .inp := h (m, τ) List.mem_cons_self
    subst hm
    exact qOuts_allInp sig ū (fun e he => h e (List.mem_cons_of_mem _ he))

/-- The head context of a clause with outputs only has no ground variable. -/
theorem qparamCtx_allOut_isG : ∀ (sig : List (IO × Ty)) (ys : List Var),
    (∀ e, e ∈ sig → e.1 = .out) → ∀ x, (qparamCtx sig ys).isG x = false
  | [], _, _, x => by simp [qparamCtx, Ctx.isG, Ctx.empty]
  | _ :: _, [], _, x => by simp [qparamCtx, Ctx.isG, Ctx.empty]
  | (m, τ) :: sig, y :: ys, h, x => by
    have hm : m = .out := h (m, τ) List.mem_cons_self
    subst hm
    have ih := qparamCtx_allOut_isG sig ys (fun e he => h e (List.mem_cons_of_mem _ he)) x
    simp only [qparamCtx, Ctx.isG, Ctx.ext] at ih ⊢
    by_cases hx : x = y
    · simp [hx]
    · simpa [hx] using ih

/-- An obligation of a clause head is in its context. -/
theorem qparamObl_dom : ∀ (sig : List (IO × Ty)) (ys : List Var) (x : Var),
    qparamObl sig ys x → qparamCtx sig ys x ≠ none
  | [], _, _, h => absurd h (by simp [qparamObl])
  | _ :: _, [], _, h => absurd h (by simp [qparamObl])
  | (m, τ) :: sig, y :: ys, x, h => by
    simp only [qparamCtx, Ctx.ext]
    by_cases hx : x = y
    · simp [hx]
    · simp only [hx, ↓reduceIte]
      cases m with
      | out =>
        rcases h with h | h
        · exact absurd h hx
        · exact qparamObl_dom sig ys x h
      | inp => exact qparamObl_dom sig ys x h

/-- Every parameter of a clause with outputs only is an obligation of its head. -/
theorem qparamObl_allOut : ∀ (sig : List (IO × Ty)) (ys : List Var),
    (∀ e, e ∈ sig → e.1 = .out) → sig.length = ys.length → ∀ y, y ∈ ys → qparamObl sig ys y
  | [], [], _, _, y, hy => absurd hy List.not_mem_nil
  | (m, τ) :: sig, x :: ys, h, hl, y, hy => by
    have hm : m = .out := h (m, τ) List.mem_cons_self
    subst hm
    rcases List.mem_cons.1 hy with rfl | hy
    · exact Or.inl rfl
    · exact Or.inr (qparamObl_allOut sig ys (fun e he => h e (List.mem_cons_of_mem _ he))
        (by simpa using hl) y hy)
  | [], _ :: _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _ => by simp at hl

/-- A parameter is mapped by `[ȳ ↦ ū]` to an actual of the type of its column, at the
instance of the call. -/
theorem qargs_zip_ty {D : Decls} {Δ : NCtx} {Γ : Ctx} {s : Inst} :
    ∀ {sig : List (IO × Ty)} {ys : List Var} {ū : List Term} {y : Var} {u : Term},
    QArgs D Δ Γ (Schema.inst sig s) ū → ys.length = sig.length →
    Subst.zip ys ū y = some u →
    ∃ io τ m, (io, τ) ∈ sig ∧ qparamCtx sig ys y = some (τ, m) ∧ HasTy D Δ Γ u (τ.isubst s)
  | [], ys, _, _, _, _, hl, hz => by
    cases ys with
    | nil => simp [Subst.zip, Subst.empty] at hz
    | cons => simp at hl
  | _ :: _, [], _, _, _, _, hl, _ => by simp at hl
  | _ :: _, _ :: _, [], _, _, _, _, hz => by simp [Subst.zip, Subst.empty] at hz
  | (io, τ) :: sig, y' :: ys, u' :: ū, y, u, h, hl, hz => by
    have h' : QArgs D Δ Γ ((io, τ.isubst s) :: Schema.inst sig s) (u' :: ū) := h
    cases h' with
    | cons hty _ hrest =>
      by_cases e : y = y'
      · subst e
        simp only [Subst.zip, Subst.upd, ↓reduceIte, Option.some.injEq] at hz
        subst hz
        exact ⟨io, τ, if io = .inp then .g else .u, List.mem_cons_self,
          by simp [qparamCtx, Ctx.ext], hty⟩
      · have hz' : Subst.zip ys ū y = some u := by simpa [Subst.zip, Subst.upd, e] using hz
        obtain ⟨io', τ', m', hmem, hctx, hty'⟩ := qargs_zip_ty hrest (by simpa using hl) hz'
        exact ⟨io', τ', m', List.mem_cons_of_mem _ hmem,
          by simp [qparamCtx, Ctx.ext, e, hctx], hty'⟩

/-- Every actual of a call is the image of a parameter, for a linear head of the same
length. -/
theorem Subst.zip_cover : ∀ (ys : List Var) (ū : List Term), ys.length = ū.length → ys.Nodup →
    ∀ u, u ∈ ū → ∃ y, Subst.zip ys ū y = some u
  | [], [], _, _, u, hu => absurd hu List.not_mem_nil
  | y :: ys, w :: ū, hl, hnd, u, hu => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact ⟨y, by simp [Subst.zip, Subst.upd]⟩
    · obtain ⟨y', hy'⟩ := Subst.zip_cover ys ū (by simpa using hl) (List.nodup_cons.1 hnd).2 u hu
      have hne : y' ≠ y := by
        intro e
        subst e
        exact (List.nodup_cons.1 hnd).1 (Subst.zip_dom ys ū y' (by rw [hy']; simp))
      exact ⟨y', by simp [Subst.zip, Subst.upd, hne, hy']⟩
  | [], _ :: _, hl, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _ => by simp at hl

/-- A parameter of a head of the same length as the actuals is mapped. -/
theorem Subst.zip_ne_none : ∀ {ys : List Var} {ū : List Term} {y : Var},
    ys.length = ū.length → y ∈ ys → Subst.zip ys ū y ≠ none
  | [], _, _, _, hy => absurd hy List.not_mem_nil
  | _ :: _, [], _, hl, _ => by simp at hl
  | y' :: ys, u :: ū, y, hl, hy => by
    simp only [Subst.zip, Subst.upd]
    by_cases e : y = y'
    · simp [e]
    · simp only [e, ↓reduceIte]
      exact Subst.zip_ne_none (by simpa using hl) ((List.mem_cons.1 hy).resolve_left e)

/-- `[ȳ ↦ ȳσ]` maps every parameter to its value under `σ`. -/
theorem Subst.zip_map_app (σ : Subst) : ∀ {ys : List Var} {y : Var},
    y ∈ ys → Subst.zip ys (ys.map σ.app) y = some (σ.app y)
  | [], _, hy => absurd hy List.not_mem_nil
  | y' :: ys, y, hy => by
    simp only [List.map, Subst.zip, Subst.upd]
    by_cases e : y = y'
    · simp [e]
    · simp only [e, ↓reduceIte]
      exact Subst.zip_map_app σ ((List.mem_cons.1 hy).resolve_left e)

/-- For a linear head, `[ȳ ↦ ū]` sends the parameters to the actuals in order. -/
theorem Subst.zip_map_self : ∀ {ys : List Var} {ū : List Term}, ys.length = ū.length →
    ys.Nodup → ys.map (Subst.zip ys ū).app = ū
  | [], [], _, _ => rfl
  | y :: ys, u :: ū, hl, hnd => by
    have hy : y ∉ ys := (List.nodup_cons.1 hnd).1
    simp only [List.map, Subst.zip, Subst.app_upd_self, List.cons.injEq, true_and]
    conv => rhs; rw [← Subst.zip_map_self (ys := ys) (ū := ū) (by simpa using hl)
      (List.nodup_cons.1 hnd).2]
    apply List.map_congr_left
    intro z hz
    have hzy : z ≠ y := fun e => hy (e ▸ hz)
    rw [Subst.app_upd_ne _ hzy]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem Schema.inst_of_closed : ∀ {sig : Schema}, (∀ e, e ∈ sig → e.2.Closed) →
    ∀ s, Schema.inst sig s = sig
  | [], _, _ => rfl
  | (m, τ) :: sig, h, s => by
    show (m, τ.isubst s) :: Schema.inst sig s = (m, τ) :: sig
    rw [(h (m, τ) List.mem_cons_self).isubst_eq,
      Schema.inst_of_closed (fun e he => h e (List.mem_cons_of_mem _ he)) s]

/-- A variable of a head context is a parameter. -/
theorem qparamCtx_mem : ∀ {sig : List (IO × Ty)} {ys : List Var} {y : Var} {τ : Ty} {m : Mode},
    qparamCtx sig ys y = some (τ, m) → y ∈ ys
  | [], _, _, _, _, h => by simp [qparamCtx, Ctx.empty] at h
  | _ :: _, [], _, _, _, h => by simp [qparamCtx, Ctx.empty] at h
  | (_, _) :: _, y' :: _, y, _, _, h => by
    simp only [qparamCtx, Ctx.ext] at h
    by_cases e : y = y'
    · subst e; exact List.mem_cons_self
    · simp only [e, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (qparamCtx_mem h)

/-- The values of the parameters of a head, in order, are constants of the active domain
of the types of the signature. -/
theorem rows_of_params {Δ : NCtx} {σ' : Subst} : ∀ {sig : List (IO × Ty)} {ys : List Var},
    ys.length = sig.length → ys.Nodup →
    (∀ y τ m, qparamCtx sig ys y = some (τ, m) → WAdom P cls root Δ τ (σ'.app y)) →
    TyL P.D Δ Ctx.empty (ys.map σ'.app) (sig.map Prod.snd) ∧
      ∀ v, v ∈ ys.map σ'.app → Adom cls root v
  | [], [], _, _, _ => ⟨.nil, by simp⟩
  | (io, τ) :: sig, y :: ys, hl, hnd, hw => by
    have hy : y ∉ ys := (List.nodup_cons.1 hnd).1
    have h0 := hw y τ (if io = .inp then .g else .u) (by simp [qparamCtx, Ctx.ext])
    have ih := rows_of_params (sig := sig) (ys := ys) (by simpa using hl) (List.nodup_cons.1 hnd).2
      (fun z τ' m hz => hw z τ' m (by
        have hzy : z ≠ y := fun e => hy (e ▸ qparamCtx_mem hz)
        simp [qparamCtx, Ctx.ext, hzy, hz]))
    refine ⟨.cons h0.2 ih.1, fun v hv => ?_⟩
    rw [List.map_cons, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact h0.1
    · exact ih.2 v hv
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl

/-- For a linear head and `σ'` that maps each parameter to its actual under `σ`, the
values of the parameters, in order, are the actuals under `σ`. -/
theorem params_eq_actuals {ys : List Var} {ū : List Term} {σ σ' : Subst}
    (hlen : ys.length = ū.length) (hnd : ys.Nodup)
    (hpar : ∀ y, Subst.zip ys ū y ≠ none → σ'.app y = ((Subst.zip ys ū).app y).subst σ) :
    ys.map σ'.app = Term.substL σ ū := by
  rw [Term.substL_eq_map, ← Subst.zip_map_self hlen hnd, List.map_map]
  apply List.map_congr_left
  intro y hy
  exact hpar y (Subst.zip_ne_none hlen hy)


/-! ### The mode argument -/

/-- The invariant of the mode argument: every variable that is ground in `Γ` has as its
value a constant of the active domain, of the type that `Γ` gives it. -/
def GInv (P : Program) (cls : Sym → List (List Var × Goal)) (root : Sym) (Δ : NCtx)
    (Γ : Ctx) (σ : Subst) : Prop :=
  ∀ x τ, Γ x = some (τ, .g) → WAdom P cls root Δ τ (σ.app x)

/-- A clause head with outputs only grounds nothing. -/
theorem ginv_head {Δ : NCtx} {sig : List (IO × Ty)} {ys : List Var}
    (hout : ∀ e, e ∈ sig → e.1 = .out) (σ : Subst) :
    GInv P cls root Δ (qparamCtx sig ys) σ := by
  intro x τ hx
  have := qparamCtx_allOut_isG sig ys hout x
  simp [Ctx.isG, hx] at this

/-- A term of a reachable clause that is ground has a constant of the active domain of
its type as its value. -/
theorem value_wadom {Δ : NCtx} {Γ : Ctx} {σ : Subst} {t : Term} {τ : Ty}
    (ht : (∃ x, t = .var x) ∨ Adom cls root t) (hty : HasTy P.D NCtx.empty Γ t τ)
    (hg : Γ.grB t = true) (hσ : GInv P cls root Δ Γ σ) :
    WAdom P cls root Δ τ (t.subst σ) := by
  rcases ht with ⟨x, rfl⟩ | ha
  · obtain ⟨m, hm⟩ := hty.var_inv
    obtain ⟨τ', hτ'⟩ := Ctx.isG_iff.mp (Ctx.grB_iff.mp hg x (by simp [Term.vars]))
    rw [hm] at hτ'
    simp only [Option.some.injEq, Prod.mk.injEq] at hτ'
    obtain ⟨rfl, rfl⟩ := hτ'
    simpa [Term.subst] using hσ x τ hm
  · rw [ha.1.subst σ]
    exact ⟨ha, hty.const_ctx ha.1⟩

/-- **The mode argument of Lemma 7.** A derivation in the model of a goal of a reachable
clause is a derivation in `lfp(T_root)`, and is the body of an instance of `T_root` in
every set closed under `T_root`; every obligation then has as its value a constant of the
active domain of its type, provided every ground variable has one. By induction on the
derivation, following the mode derivation of the goal (§2.4). A call reads the clauses of
the called predicate at the instance recorded at the call, typed there by Lemma 10(a). -/
theorem derives_adom (hok : P.ClausesOk cls) (hD : P.D.DataWF) (he : Eligible P cls root)
    {Δ : NCtx} :
    ∀ {σ : Subst} {G : Goal}, Derives P cls (WVal P Δ) σ G →
      ∀ {O : VSet} {Γ : Ctx}, PTyped P.D NCtx.empty O Γ G → Good P cls root G →
        GInv P cls root Δ Γ σ → (∀ x, O x → Γ x ≠ none) →
        Derives P cls (WAdom P cls root Δ) σ G ∧
          (∀ I, TClosed P cls root Δ I → TBody P (WAdom P cls root Δ) I σ G) ∧
          ∀ x τ m, O x → Γ x = some (τ, m) → WAdom P cls root Δ τ (σ.app x) := by
  intro σ G h
  induction h with
  | nil =>
    intro O Γ ht _ hσ _
    cases ht with
    | nil hO =>
      refine ⟨.nil, fun _ _ => .nil, fun x τ m hx hm => ?_⟩
      obtain ⟨τ', hτ'⟩ := Ctx.isG_iff.mp (hO x hx)
      rw [hm] at hτ'
      simp only [Option.some.injEq, Prod.mk.injEq] at hτ'
      obtain ⟨rfl, rfl⟩ := hτ'
      exact hσ x τ hm
  | @unify σ t₁ t₂ G heq _ ih =>
    intro O Γ ht hgood hσ hO
    cases ht with
    | unify hty₁ hty₂ ht' =>
      obtain ⟨h₁, h₂, hgood'⟩ := hgood.unify
      have hσ' : GInv P cls root Δ (Γ.markEq t₁ t₂) σ := by
        intro x τ hx
        unfold Ctx.markEq at hx
        by_cases hgr : (Γ.grB t₁ || Γ.grB t₂) = true
        · simp only [hgr, ↓reduceIte] at hx
          obtain ⟨m₀, hm₀, hm⟩ := Ctx.mark_eq_some.mp hx
          by_cases hin : x ∈ t₁.vars ++ t₂.vars
          · -- one side is ground: both have its value, at their common type
            have hval := (Bool.or_eq_true_iff.mp hgr).elim
              (fun hg => value_wadom h₁ hty₁ hg hσ)
              (fun hg => by rw [heq]; exact value_wadom h₂ hty₂ hg hσ)
            rcases List.mem_append.1 hin with hin | hin
            · rcases h₁ with ⟨y, rfl⟩ | ha
              · simp only [Term.vars, List.mem_singleton] at hin
                subst hin
                obtain ⟨m', hm'⟩ := hty₁.var_inv
                rw [hm₀] at hm'
                simp only [Option.some.injEq, Prod.mk.injEq] at hm'
                rw [hm'.1]
                simpa [Term.subst] using hval
              · exact absurd hin (by rw [ha.1.vars_nil]; simp)
            · rcases h₂ with ⟨y, rfl⟩ | ha
              · simp only [Term.vars, List.mem_singleton] at hin
                subst hin
                obtain ⟨m', hm'⟩ := hty₂.var_inv
                rw [hm₀] at hm'
                simp only [Option.some.injEq, Prod.mk.injEq] at hm'
                rw [hm'.1]
                rw [heq] at hval
                simpa [Term.subst] using hval
              · exact absurd hin (by rw [ha.1.vars_nil]; simp)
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
      obtain ⟨hd, htb, hobl⟩ := ih ht' hgood' hσ' hO'
      refine ⟨.unify heq hd, fun I hI => .unify heq (htb I hI), fun x τ m hx hm => ?_⟩
      obtain ⟨m', hm'⟩ := Ctx.markEq_some (t₁ := t₁) (t₂ := t₂) hm
      exact hobl x τ m' hx hm'
  | @ex σ x τ G v hv _ ih =>
    intro O Γ ht hgood hσ hO
    cases ht with
    | ex hx ht' =>
      have hσ' : GInv P cls root Δ (Γ.ext x τ .u) (σ.upd x v) := by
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
      obtain ⟨hd, htb, hobl⟩ := ih ht' hgood.ex hσ' hO'
      have hvx : WAdom P cls root Δ τ v := by
        have := hobl x τ .u (Or.inr rfl) (by simp [Ctx.ext])
        rwa [Subst.app_upd_self] at this
      refine ⟨.ex v hvx hd, fun I hI => .ex v hvx (htb I hI), fun y τ' m hy hm => ?_⟩
      have hyx : y ≠ x := fun e => hO y hy (e ▸ hx)
      have := hobl y τ' m (Or.inl hy) (by simp [Ctx.ext, hyx, hm])
      rwa [Subst.app_upd_ne _ hyx] at this
  | @builtin σ b ū G sch hb hc _ ih =>
    intro O Γ ht hgood hσ hO
    cases ht with
    | call hq ht' =>
      obtain ⟨⟨sch', hsch', hinp⟩, hgood'⟩ := hgood.call_builtin
      obtain ⟨sig, ⟨sch'', hsch'', s, _, rfl⟩, _, rfl⟩ := hq
      rw [hsch'] at hsch''
      cases hsch''
      have hnil : qOuts (sch'.inst s) ū = [] :=
        qOuts_allInp _ ū (fun e he => by
          obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 he
          exact hinp e₀ he₀)
      rw [hnil] at ht'
      simp only [Term.varsL, Ctx.mark_nil] at ht'
      obtain ⟨hd, htb, hobl⟩ := ih ht' hgood' hσ hO
      exact ⟨.builtin hb hc hd, fun I hI => .builtin hb hc (htb I hI), hobl⟩
  | @call σ p ū G c σ' hc hlen₀ hpar _ _ ihb ihg =>
    intro O Γ ht hgood hσ hO
    cases ht with
    | call hq ht' =>
      obtain ⟨hargs, hreach, hgood'⟩ := hgood.call_user
      obtain ⟨sig₀, hsig₀, hout⟩ := he.outs p.sym hreach
      have hout₁ : ∀ e, e ∈ sig₀ → e.1 = .out := fun e he' => (hout e he').1
      obtain ⟨sig, ⟨sig₀', hsig₀', hinst, rfl⟩, hqa, rfl⟩ := hq
      rw [hsig₀] at hsig₀'
      cases hsig₀'
      have hcok := hok.pred p.sym sig₀ hsig₀ c hc
      -- the callee's clause, read at the instance of the call, is typed (Lemma 10(a))
      have hcok' : PureClauseOk P.D sig₀ c.1 (c.2.tsubst p.inst) := by
        have := PureClauseOk.inst hD hinst hcok
        rwa [Schema.inst_of_closed (fun e he' => (hout e he').2)] at this
      obtain ⟨hdb, htbb, hparams⟩ := ihb hcok'.typed ((clause_good he hreach hc).tsubst p.inst)
        (ginv_head hout₁ σ') (qparamObl_dom sig₀ c.1)
      have hlen : (Schema.inst sig₀ p.inst).length = ū.length := QArgs.length_eq hqa
      have hallOut : ∀ e, e ∈ Schema.inst sig₀ p.inst → e.1 = .out := by
        intro e he'
        obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.1 he'
        exact hout₁ e₀ he₀
      rw [qOuts_allOut _ ū hallOut hlen] at ht'
      -- every variable of the actuals has the value of a parameter, of its type
      have hσ' : GInv P cls root Δ (Γ.mark (Term.varsL ū)) σ := by
        intro x τ hx
        obtain ⟨m₀, hm₀, hm⟩ := Ctx.mark_eq_some.mp hx
        by_cases hin : x ∈ Term.varsL ū
        · obtain ⟨u, hu, hxu⟩ := Term.mem_varsL.1 hin
          rcases hargs u hu with ⟨z, rfl⟩ | ha
          · simp only [Term.vars, List.mem_singleton] at hxu
            subst hxu
            obtain ⟨y, hy⟩ := Subst.zip_cover c.1 ū hlen₀ hcok.linear (.var x) hu
            obtain ⟨io, τy, my, hmem, hτy, htyu⟩ := qargs_zip_ty hqa hcok.arity hy
            have hyobl : qparamObl sig₀ c.1 y :=
              qparamObl_allOut sig₀ c.1 hout₁ hcok.arity.symm y
                (Subst.zip_dom c.1 ū y (by rw [hy]; simp))
            have hw := hparams y τy my hyobl hτy
            rw [hpar y (by rw [hy]; simp), Subst.app_of_some hy] at hw
            obtain ⟨m', hm'⟩ := htyu.var_inv
            rw [hm₀, (hout (io, τy) hmem).2.isubst_eq] at hm'
            simp only [Option.some.injEq, Prod.mk.injEq] at hm'
            rw [hm'.1]
            simpa [Term.subst] using hw
          · exact absurd hxu (by rw [ha.1.vars_nil]; simp)
        · simp only [hin, ↓reduceIte] at hm
          subst hm
          exact hσ x τ hm₀
      have hO' : ∀ x, O x → (Γ.mark (Term.varsL ū)) x ≠ none :=
        fun x hx e => hO x hx (Ctx.mark_eq_none.mp e)
      have hw : ∀ y τ m, qparamCtx sig₀ c.1 y = some (τ, m) → WAdom P cls root Δ τ (σ'.app y) :=
        fun y τ m hy => hparams y τ m
          (qparamObl_allOut sig₀ c.1 hout₁ hcok.arity.symm y (qparamCtx_mem hy)) hy
      have hrows := rows_of_params (Δ := Δ) hcok.arity hcok.linear hw
      obtain ⟨hdg, htbg, hobl⟩ := ihg ht' hgood' hσ' hO'
      refine ⟨.call σ' hc hlen₀ hpar hdb hdg, fun I hI => .call ?_ (htbg I hI),
        fun x τ m hx hm => ?_⟩
      · have := hI p.sym sig₀ c σ' p.inst hreach hsig₀ hc hinst hrows.1
          (fun y hy => hrows.2 _ (List.mem_map_of_mem hy)) (htbb I hI)
        rwa [params_eq_actuals hlen₀ hcok.linear hpar] at this
      · obtain ⟨m', hm'⟩ := Ctx.mark_some (xs := Term.varsL ū) hm
        exact hobl x τ m' hx hm'
  -- Eligibility as v0.11 has it: no negated call and no aggregate in a reachable clause.
  | neg _ _ _ => intro _ _ _ hgood _ _; exact hgood.2.2.2.elim
  | agg _ _ _ => intro _ _ _ hgood _ _; exact hgood.2.2.2.elim

/-- The parameters of a clause instance that the model derives, read at an instance
substitution: constants of the active domain, of the types of the signature; and its body
is the body of an instance of `T_root` in every set closed under `T_root`. -/
theorem params_wadom (hok : P.ClausesOk cls) (hD : P.D.DataWF) (he : Eligible P cls root)
    {Δ : NCtx} {q : Sym} (hq : PReach cls root q) {sig : List (IO × Ty)}
    (hsig : P.D.predSig q = some sig) {c : List Var × Goal} (hc : c ∈ cls q) {s : Inst}
    (hs : InstSubst P.D s) {σ' : Subst} (hb : Derives P cls (WVal P Δ) σ' (c.2.tsubst s)) :
    Derives P cls (WAdom P cls root Δ) σ' (c.2.tsubst s) ∧
      (∀ I, TClosed P cls root Δ I → TBody P (WAdom P cls root Δ) I σ' (c.2.tsubst s)) ∧
      ∀ y τ m, qparamCtx sig c.1 y = some (τ, m) → WAdom P cls root Δ τ (σ'.app y) := by
  obtain ⟨sig₀, hsig₀, hout⟩ := he.outs q hq
  rw [hsig] at hsig₀
  cases hsig₀
  have hout₁ : ∀ e, e ∈ sig → e.1 = .out := fun e he' => (hout e he').1
  have hcok := hok.pred q sig hsig c hc
  have hcok' : PureClauseOk P.D sig c.1 (c.2.tsubst s) := by
    have := PureClauseOk.inst hD hs hcok
    rwa [Schema.inst_of_closed (fun e he' => (hout e he').2)] at this
  obtain ⟨hdb, htb, hparams⟩ := derives_adom hok hD he hb hcok'.typed
    ((clause_good he hq hc).tsubst s) (ginv_head hout₁ σ') (qparamObl_dom sig c.1)
  exact ⟨hdb, htb, fun y τ m hy => hparams y τ m
    (qparamObl_allOut sig c.1 hout₁ hcok.arity.symm y (qparamCtx_mem hy)) hy⟩

/-! ### Lemma 7 -/

/-- An atom of a reachable predicate in the model is in `lfp(T_root)`, at the same
instance. -/
theorem model_inExt (hok : P.ClausesOk cls) (hD : P.D.DataWF) (he : Eligible P cls root)
    {Δ : NCtx} {q : Sym} (hq : PReach cls root q) {vs : List Term}
    (h : Model P cls Δ q vs) : InExt P cls root Δ q vs := by
  obtain ⟨s, hs, h⟩ := h
  cases h with
  | call σ' hc hlen hpar hb _ =>
    obtain ⟨sig, hsig, _⟩ := he.outs q hq
    exact ⟨s, hs, .call σ' hc hlen hpar (params_wadom hok hD he hq hsig hc hs hb).1 .nil⟩

/-- The witnesses of `T_root` are values of the world. -/
theorem WAdom.wval {Δ : NCtx} {τ : Ty} {v : Term} (hv : WAdom P cls root Δ τ v) :
    WVal P Δ τ v :=
  ⟨fun z hz => by rw [hv.1.1.vars_nil] at hz; simp at hz, hv.2⟩

/-- An atom of `lfp(T_root)` is in the model. -/
theorem inExt_model {Δ : NCtx} {q : Sym} {vs : List Term} (h : InExt P cls root Δ q vs) :
    Model P cls Δ q vs := by
  obtain ⟨s, hs, h⟩ := h
  exact ⟨s, hs, Derives.mono (fun _ _ hv => hv.wval) h⟩

/-- **Lemma 7 (Active-domain adequacy).** For a predicate `q` reachable from a
GPU-eligible `root`, `q(vs)` is in the model `M_{Cls,Δ}` exactly when it is in
`lfp(T_root)`. -/
theorem lemma7 (hok : P.ClausesOk cls) (hD : P.D.DataWF) (he : Eligible P cls root)
    {Δ : NCtx} {q : Sym} (hq : PReach cls root q) (vs : List Term) :
    Model P cls Δ q vs ↔ InExt P cls root Δ q vs :=
  ⟨model_inExt hok hD he hq, inExt_model⟩

/-- **Lemma 7, the rows.** The arguments of an atom of a reachable predicate in the model
are constants of the active domain, each of the type of its column, although the
universes of the column types may contain names. -/
theorem lemma7_rows (hok : P.ClausesOk cls) (hD : P.D.DataWF) (he : Eligible P cls root)
    {Δ : NCtx} {q : Sym} (hq : PReach cls root q) {vs : List Term} (h : Model P cls Δ q vs)
    {sig : List (IO × Ty)} (hsig : P.D.predSig q = some sig) :
    TyL P.D Δ Ctx.empty vs (sig.map Prod.snd) ∧ ∀ v, v ∈ vs → Adom cls root v := by
  obtain ⟨s, hs, h⟩ := h
  cases h with
  | @call _ _ _ _ c σ' hc hlen hpar hb _ =>
    have hcok := hok.pred q sig hsig c hc
    obtain ⟨_, _, hw⟩ := params_wadom hok hD he hq hsig hc hs hb
    have hvs : c.1.map σ'.app = vs := by
      rw [params_eq_actuals hlen hcok.linear hpar, Term.substL_empty]
    rw [← hvs]
    exact rows_of_params hcok.arity hcok.linear hw

/-- `lfp(T_root)` is the same in every world. -/
theorem InExt.world {Δ Δ' : NCtx} {q : Sym} {vs : List Term} (h : InExt P cls root Δ q vs) :
    InExt P cls root Δ' q vs := by
  obtain ⟨s, hs, h⟩ := h
  exact ⟨s, hs, Derives.mono (fun _ _ hv => hv.world) h⟩

/-- **Lemma 7, the world.** Whether an atom of a reachable predicate is in the model does
not depend on the world. -/
theorem lemma7_world (hok : P.ClausesOk cls) (hD : P.D.DataWF) (he : Eligible P cls root)
    {Δ Δ' : NCtx} {q : Sym} (hq : PReach cls root q) (vs : List Term) :
    Model P cls Δ q vs ↔ Model P cls Δ' q vs :=
  ⟨fun h => inExt_model (model_inExt hok hD he hq h).world,
   fun h => inExt_model (model_inExt hok hD he hq h).world⟩

/-! ### `InExtAt` is the least fixpoint of `T_root` -/

/-- A body that holds in `InExtAt` is derived with the witnesses of `T_root`. -/
theorem TBody.derives {Δ : NCtx} {σ : Subst} {G : Goal}
    (h : TBody P (WAdom P cls root Δ) (fun p vs => InExtAt P cls root Δ p vs) σ G) :
    Derives P cls (WAdom P cls root Δ) σ G := by
  induction h with
  | nil => exact .nil
  | unify he _ ih => exact .unify he ih
  | ex v hv _ ih => exact .ex v hv ih
  | builtin hb hc _ ih => exact .builtin hb hc ih
  | @call σ p ū G hI _ ih =>
    cases hI with
    | @call _ _ _ _ c' σ'' hc' hlen' hpar' hb' _ =>
      refine .call σ'' hc' (by rw [hlen', Term.length_substL]) (fun y hy => ?_) hb' ih
      obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hy
      have hz : Subst.zip c'.1 (Term.substL σ ū) y = some (u.subst σ) := by
        rw [Subst.zip_substL, hu]; rfl
      rw [hpar' y (by rw [hz]; simp), Subst.app_of_some hz, Term.subst_empty,
        Subst.app_of_some hu]

/-- `InExtAt` is closed under `T_root`. -/
theorem inExt_closed {Δ : NCtx} :
    TClosed P cls root Δ (fun p vs => InExtAt P cls root Δ p vs) := by
  intro q sig c σ s _ _ hc _ _ _ hbody
  refine .call σ hc (by simp) (fun y hy => ?_) hbody.derives .nil
  have hz := Subst.zip_map_app σ (Subst.zip_dom c.1 _ y hy)
  rw [Subst.app_of_some hz, Term.subst_empty]

/-- `InExtAt` is contained in every set of atoms closed under `T_root`: it is the least
one, and by Knaster–Tarski the least fixpoint `lfp(T_root)`. -/
theorem inExt_least (hok : P.ClausesOk cls) (hD : P.D.DataWF) (he : Eligible P cls root)
    {Δ : NCtx} {I : Ref → List Term → Prop} (hI : TClosed P cls root Δ I) {q : Sym}
    (hq : PReach cls root q) {s : Inst} (hs : InstSubst P.D s) {vs : List Term}
    (h : InExtAt P cls root Δ ⟨q, s⟩ vs) : I ⟨q, s⟩ vs := by
  cases h with
  | @call _ _ _ _ c σ' hc hlen hpar hb _ =>
    obtain ⟨sig, hsig, _⟩ := he.outs q hq
    have hcok := hok.pred q sig hsig c hc
    obtain ⟨_, htb, hw⟩ :=
      params_wadom hok hD he hq hsig hc hs (Derives.mono (fun _ _ hv => hv.wval) hb)
    have hrows := rows_of_params (Δ := Δ) hcok.arity hcok.linear hw
    have := hI q sig c σ' s hq hsig hc hs hrows.1
      (fun y hy => hrows.2 _ (List.mem_map_of_mem hy)) (htb I hI)
    rwa [params_eq_actuals hlen hcok.linear hpar, Term.substL_empty] at this

/-! ### The rows of `ext(p)` are well-typed -/

/-- Where `bulkExt` is `ext(p)` of GPU-eligible predicates, its rows are well-typed: the
standing hypothesis `bulkTyped` of `Program.OkC` holds. -/
theorem bulkTyped_of_ext (hok : P.ClausesOk cls) (hD : P.D.DataWF)
    (hext : ∀ p ā, P.bulkExt p ā → Eligible P cls p ∧ InExt P cls p NCtx.empty p ā) :
    ∀ p sig ā, HasPredSig P.D (.user p) sig → P.bulkExt p.sym ā →
      TyL P.D NCtx.empty Ctx.empty ā (sig.map Prod.snd) := by
  intro p sig ā hps hb
  obtain ⟨he, hin⟩ := hext p.sym ā hb
  obtain ⟨sig₀, hsig₀, _, rfl⟩ := hps
  obtain ⟨sig₁, hsig₁, hout⟩ := he.outs p.sym .refl
  rw [hsig₀] at hsig₁
  cases hsig₁
  rw [Schema.inst_of_closed (fun e he' => (hout e he').2)]
  exact (lemma7_rows hok hD he .refl (inExt_model hin) hsig₀).1

end StreamLog
