/-
StreamLog v0.10.1, §4.2: **Lemma 10(a), instantiation**, and the facts about
types and declarations it rests on (§1.2, §1.9).

Let `σ` be an instance substitution: it maps every name-free parameter to a
name-free type (`InstSubst`). Lemma 10(a) says

* if `τ` is name-free, so is `τσ` (`Ty.NameFree.isubst`);
* if `Γ;Δ ⊢ t : τ` then `Γσ;Δσ ⊢ t : τσ` (`HasTy.inst`);
* if `Γ;Δ ⊢q p(ū) ⇒ Γ₁` then `Γσ;Δσ ⊢q p(ū) ⇒ Γ₁σ` (`Query.inst`);
* if `O;Γ;Δ ⊢ₚ G` then `O;Γσ;Δσ ⊢ₚ Gσ` (`PTyped.inst`);
* if `O;Γ;Δ;Π ⊢ P` then `O;Γσ;Δσ;Πσ ⊢ Pσ` (`Typed.inst`);

modes and obligations unchanged, and in particular a clause that is
well-typed with its parameters is well-typed at every instance of its
signature (`PureClauseOk.inst`, `ProcClauseOk.inst`).

`Gσ` and `Pσ` (`Goal.tsubst`, `Proc.tsubst`) apply `σ` to the types written in
binders and, since the mechanization records the instance of a call at the
call (`Ref`, `Syntax.lean`), to those recorded instances (`σ'` becomes the
composite `σ'σ`, as in the sketch of Lemma 10(a)); terms are not changed.

The statements need one well-formedness condition of §1.9 on the data
declarations: the only parameters in the argument types of a constructor are
those of its declaration (`Decls.DataWF`). It enters through (con) and through
the constructor argument types of a reachable instance in `Ty.HasNames`. The
clause corollary for procedures needs in addition that the payload types of
`Ext` are closed (`Decls.ExtClosed`, §1.9), because a procedure clause is
typed under `Δ₀`.
-/
import StreamLog.ConfigTyping
import StreamLog.Basic
import StreamLog.RegressionTP

namespace StreamLog

/-! ### Parameters of a type; closed types -/

theorem Ty.mem_paramsL {π : TParam} : ∀ {τs : List Ty}, π ∈ Ty.paramsL τs ↔ ∃ τ, τ ∈ τs ∧ π ∈ τ.params
  | [] => by simp [Ty.paramsL]
  | τ :: τs => by
    simp only [Ty.paramsL, List.mem_append, List.mem_cons, Ty.mem_paramsL (τs := τs)]
    constructor
    · rintro (h | ⟨τ', h', hπ⟩)
      · exact ⟨τ, Or.inl rfl, h⟩
      · exact ⟨τ', Or.inr h', hπ⟩
    · rintro ⟨τ', (rfl | h'), hπ⟩
      · exact Or.inl hπ
      · exact Or.inr ⟨τ', h', hπ⟩

mutual
/-- A type depends only on the values of `σ` at its parameters. -/
theorem Ty.isubst_congr {σ σ' : Inst} :
    ∀ τ : Ty, (∀ π, π ∈ τ.params → σ π = σ' π) → τ.isubst σ = τ.isubst σ'
  | .base _, _ => rfl
  | .param π, h => h π (by simp [Ty.params])
  | .data d args, h => by
    simp only [Ty.isubst]
    rw [Ty.isubstL_congr args (fun π hπ => h π (by simpa [Ty.params] using hπ))]
  | .ch τ, h => by
    simp only [Ty.isubst]
    rw [Ty.isubst_congr τ (fun π hπ => h π (by simpa [Ty.params] using hπ))]
  | .fut τ, h => by
    simp only [Ty.isubst]
    rw [Ty.isubst_congr τ (fun π hπ => h π (by simpa [Ty.params] using hπ))]
  | .set τ, h => by
    simp only [Ty.isubst]
    rw [Ty.isubst_congr τ (fun π hπ => h π (by simpa [Ty.params] using hπ))]
  | .snd τ, h => by
    simp only [Ty.isubst]
    rw [Ty.isubst_congr τ (fun π hπ => h π (by simpa [Ty.params] using hπ))]
  | .rcv τ, h => by
    simp only [Ty.isubst]
    rw [Ty.isubst_congr τ (fun π hπ => h π (by simpa [Ty.params] using hπ))]
  | .msg τ σs, h => by
    simp only [Ty.isubst]
    rw [Ty.isubst_congr τ (fun π hπ => h π (by simp [Ty.params, hπ])),
      Ty.isubstL_congr σs (fun π hπ => h π (by simp [Ty.params, hπ]))]
theorem Ty.isubstL_congr {σ σ' : Inst} :
    ∀ τs : List Ty, (∀ π, π ∈ Ty.paramsL τs → σ π = σ' π) → Ty.isubstL σ τs = Ty.isubstL σ' τs
  | [], _ => rfl
  | τ :: τs, h => by
    simp only [Ty.isubstL]
    rw [Ty.isubst_congr τ (fun π hπ => h π (by simp [Ty.paramsL, hπ])),
      Ty.isubstL_congr τs (fun π hπ => h π (by simp [Ty.paramsL, hπ]))]
end

/-- A closed type is left alone by every instance substitution. -/
theorem Ty.Closed.isubst_eq {τ : Ty} (h : τ.Closed) (σ : Inst) : τ.isubst σ = τ := by
  rw [Ty.isubst_congr (σ' := Inst.id) τ (fun π hπ => by
    unfold Ty.Closed at h; rw [h] at hπ; cases hπ), Ty.isubst_id]

mutual
/-- The parameters of `τσ` are those of the `σ π` for the parameters `π` of `τ`. -/
theorem Ty.params_isubst {σ : Inst} {π' : TParam} :
    ∀ τ : Ty, π' ∈ (τ.isubst σ).params → ∃ π, π ∈ τ.params ∧ π' ∈ (σ π).params
  | .base _, h => by simp [Ty.isubst, Ty.params] at h
  | .param π, h => ⟨π, by simp [Ty.params], h⟩
  | .data d args, h => by
    simp only [Ty.isubst, Ty.params] at h
    obtain ⟨π, hπ, h'⟩ := Ty.paramsL_isubstL args h
    exact ⟨π, by simpa [Ty.params] using hπ, h'⟩
  | .ch τ, h => by
    simp only [Ty.isubst, Ty.params] at h
    obtain ⟨π, hπ, h'⟩ := Ty.params_isubst τ h
    exact ⟨π, by simpa [Ty.params] using hπ, h'⟩
  | .fut τ, h => by
    simp only [Ty.isubst, Ty.params] at h
    obtain ⟨π, hπ, h'⟩ := Ty.params_isubst τ h
    exact ⟨π, by simpa [Ty.params] using hπ, h'⟩
  | .set τ, h => by
    simp only [Ty.isubst, Ty.params] at h
    obtain ⟨π, hπ, h'⟩ := Ty.params_isubst τ h
    exact ⟨π, by simpa [Ty.params] using hπ, h'⟩
  | .snd τ, h => by
    simp only [Ty.isubst, Ty.params] at h
    obtain ⟨π, hπ, h'⟩ := Ty.params_isubst τ h
    exact ⟨π, by simpa [Ty.params] using hπ, h'⟩
  | .rcv τ, h => by
    simp only [Ty.isubst, Ty.params] at h
    obtain ⟨π, hπ, h'⟩ := Ty.params_isubst τ h
    exact ⟨π, by simpa [Ty.params] using hπ, h'⟩
  | .msg τ σs, h => by
    simp only [Ty.isubst, Ty.params, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨π, hπ, h'⟩ := Ty.params_isubst τ h
      exact ⟨π, by simp [Ty.params, hπ], h'⟩
    · obtain ⟨π, hπ, h'⟩ := Ty.paramsL_isubstL σs h
      exact ⟨π, by simp [Ty.params, hπ], h'⟩
theorem Ty.paramsL_isubstL {σ : Inst} {π' : TParam} :
    ∀ τs : List Ty, π' ∈ Ty.paramsL (Ty.isubstL σ τs) →
      ∃ π, π ∈ Ty.paramsL τs ∧ π' ∈ (σ π).params
  | [], h => by simp [Ty.isubstL, Ty.paramsL] at h
  | τ :: τs, h => by
    simp only [Ty.isubstL, Ty.paramsL, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨π, hπ, h'⟩ := Ty.params_isubst τ h
      exact ⟨π, by simp [Ty.paramsL, hπ], h'⟩
    · obtain ⟨π, hπ, h'⟩ := Ty.paramsL_isubstL τs h
      exact ⟨π, by simp [Ty.paramsL, hπ], h'⟩
end

/-- Under a closed instance substitution every type becomes closed. -/
theorem Ty.isubst_closed {σ : Inst} (hσ : σ.Closed) (τ : Ty) : (τ.isubst σ).Closed := by
  unfold Ty.Closed
  cases h : (τ.isubst σ).params with
  | nil => rfl
  | cons π' _ =>
    obtain ⟨π, _, h'⟩ := Ty.params_isubst τ (π' := π') (by rw [h]; exact List.mem_cons_self)
    have := hσ π
    unfold Ty.Closed at this
    rw [this] at h'
    cases h'

/-! ### The instance substitution of a data instance -/

theorem instOf_not_mem : ∀ {πs : List TParam} {targs : List Ty} {π : TParam},
    π ∉ πs → instOf πs targs π = .param π
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | π' :: πs, τ :: τs, π, h => by
    show (if π = π' then τ else instOf πs τs π) = .param π
    rw [ite_eq_right (fun e : π = π' => h (e ▸ List.mem_cons_self))]
    exact instOf_not_mem (fun hm => h (List.mem_cons_of_mem _ hm))

theorem instOf_map (σ : Inst) : ∀ {πs : List TParam} {targs : List Ty} {π : TParam},
    targs.length = πs.length → π ∈ πs →
      instOf πs (targs.map (Ty.isubst σ)) π = (instOf πs targs π).isubst σ
  | [], _, _, _, h => absurd h List.not_mem_nil
  | _ :: _, [], _, hl, _ => by cases hl
  | π' :: πs, τ :: τs, π, hl, hm => by
    show (if π = π' then τ.isubst σ else instOf πs (τs.map (Ty.isubst σ)) π) =
      (if π = π' then τ else instOf πs τs π).isubst σ
    by_cases e : π = π'
    · rw [ite_eq_left e, ite_eq_left e]
    · rw [ite_eq_right e, ite_eq_right e]
      exact instOf_map σ (by simpa using hl) ((List.mem_cons.mp hm).resolve_left e)

/-- The constructor argument types at the instance `δ(targs)σ` are those at
`δ(targs)` with `σ` applied, for a constructor type whose parameters are among
those of the declaration. -/
theorem isubst_instOf_map {σ : Inst} {πs : List TParam} {targs : List Ty} {τ : Ty}
    (hl : targs.length = πs.length) (hp : ∀ π, π ∈ τ.params → π ∈ πs) :
    τ.isubst (instOf πs (targs.map (Ty.isubst σ))) = (τ.isubst (instOf πs targs)).isubst σ := by
  rw [Ty.isubst_comp]
  exact Ty.isubst_congr τ (fun π hπ => instOf_map σ hl (hp π hπ))

/-! ### Lemma 10(a), types: name-free is kept -/

section NameFree

variable {D : Decls} {σ : Inst}

/-- If `τσ` is not name-free, neither is `τ`: a name in `τσ` comes from a name
in `τ`, or from `σ π` for a parameter `π` of `τ`, and then `π` is unrestricted
because `σ` maps name-free parameters to name-free types. -/
theorem Ty.HasNames.of_isubst (hD : D.DataWF) (hσ : InstSubst D σ) {τ' : Ty}
    (h : τ'.HasNames D) : ∀ τ : Ty, τ' = τ.isubst σ → τ.HasNames D := by
  have hpar : ∀ {τ₀ : Ty} (π : TParam), τ₀.HasNames D → σ π = τ₀ → (Ty.param π).HasNames D := by
    intro τ₀ π h₀ e
    cases hnf : π.nf
    · exact .param hnf
    · exact absurd (e ▸ h₀) (hσ π hnf)
  induction h with
  | ch =>
    intro τ e
    cases τ with
    | base _ => cases e
    | param π => exact hpar π .ch e.symm
    | data _ _ => cases e
    | ch _ => exact .ch
    | fut _ => cases e
    | set _ => cases e
    | snd _ => cases e
    | rcv _ => cases e
    | msg _ _ => cases e
  | fut =>
    intro τ e
    cases τ with
    | base _ => cases e
    | param π => exact hpar π .fut e.symm
    | data _ _ => cases e
    | ch _ => cases e
    | fut _ => exact .fut
    | set _ => cases e
    | snd _ => cases e
    | rcv _ => cases e
    | msg _ _ => cases e
  | snd =>
    intro τ e
    cases τ with
    | param π => exact hpar π .snd e.symm
    | snd _ => exact .snd
    | _ => cases e
  | rcv =>
    intro τ e
    cases τ with
    | param π => exact hpar π .rcv e.symm
    | rcv _ => exact .rcv
    | _ => cases e
  | msg =>
    intro τ e
    cases τ with
    | param π => exact hpar π .msg e.symm
    | msg _ _ => exact .msg
    | _ => cases e
  | param hnf' =>
    intro τ e
    cases τ with
    | base _ => cases e
    | param π => exact hpar π (.param hnf') e.symm
    | data _ _ => cases e
    | ch _ => cases e
    | fut _ => cases e
    | set _ => cases e
    | snd _ => cases e
    | rcv _ => cases e
    | msg _ _ => cases e
  | set h₀ ih =>
    intro τ e
    cases τ with
    | base _ => cases e
    | param π => exact hpar π (.set h₀) e.symm
    | data _ _ => cases e
    | ch _ => cases e
    | fut _ => cases e
    | set τ₁ =>
      rw [Ty.isubst_set] at e
      exact .set (ih τ₁ (Ty.set.inj e))
    | snd _ => cases e
    | rcv _ => cases e
    | msg _ _ => cases e
  | arg hm h₀ ih =>
    intro τ e
    cases τ with
    | base _ => cases e
    | param π => exact hpar π (.arg hm h₀) e.symm
    | data d targs =>
      rw [Ty.isubst_data] at e
      obtain ⟨rfl, rfl⟩ := Ty.data.inj e
      obtain ⟨τ₁, hτ₁, rfl⟩ := List.mem_map.mp hm
      exact .arg hτ₁ (ih τ₁ rfl)
    | ch _ => cases e
    | fut _ => cases e
    | set _ => cases e
    | snd _ => cases e
    | rcv _ => cases e
    | msg _ _ => cases e
  | @data δ g τs πs targs' τc hg hp hl hτ h₀ ih =>
    intro τ e
    cases τ with
    | base _ => cases e
    | param π => exact hpar π (.data hg hp hl hτ h₀) e.symm
    | data d targs =>
      rw [Ty.isubst_data] at e
      obtain ⟨rfl, rfl⟩ := Ty.data.inj e
      have hl' : targs.length = πs.length := by simpa using hl
      have e2 := isubst_instOf_map (σ := σ) (τ := τc) hl' (hD g τs _ πs hg hp τc hτ)
      exact .data hg hp hl' hτ (ih _ e2)
    | ch _ => cases e
    | fut _ => cases e
    | set _ => cases e
    | snd _ => cases e
    | rcv _ => cases e
    | msg _ _ => cases e

/-- **Lemma 10(a), first part.** If `τ` is name-free, so is `τσ`. -/
theorem Ty.NameFree.isubst (hD : D.DataWF) (hσ : InstSubst D σ) {τ : Ty}
    (h : τ.NameFree D) : (τ.isubst σ).NameFree D :=
  fun h' => h (h'.of_isubst hD hσ τ rfl)

/-- The composite of two instance substitutions is one. -/
theorem InstSubst.comp (hD : D.DataWF) {σ' : Inst} (h' : InstSubst D σ') (hσ : InstSubst D σ) :
    InstSubst D (σ'.comp σ) :=
  fun π hπ => (h' π hπ).isubst hD hσ

/-- The instance substitution of `δ(targs)σ` is one if that of `δ(targs)` is. -/
theorem InstSubst.instOf_map (hD : D.DataWF) (hσ : InstSubst D σ) {πs : List TParam}
    {targs : List Ty} (hl : targs.length = πs.length) (h : InstSubst D (instOf πs targs)) :
    InstSubst D (instOf πs (targs.map (Ty.isubst σ))) := by
  intro π hπ
  by_cases hm : π ∈ πs
  · rw [_root_.StreamLog.instOf_map σ hl hm]
    exact (h π hπ).isubst hD hσ
  · rw [instOf_not_mem hm]
    exact Ty.NameFree.param D hπ

end NameFree

/-! ### Instance substitution on contexts and on syntax -/

section CtxLemmas

variable {σ : Inst}

@[simp] theorem Ctx.tsubst_empty : Ctx.empty.tsubst σ = Ctx.empty := rfl
@[simp] theorem NCtx.tsubst_empty : NCtx.empty.tsubst σ = NCtx.empty := rfl
@[simp] theorem PCtx.tsubst_empty : PCtx.empty.tsubst σ = PCtx.empty := rfl

theorem Ctx.tsubst_some {Γ : Ctx} {x : Var} {τ : Ty} {m : Mode} (h : Γ x = some (τ, m)) :
    Γ.tsubst σ x = some (τ.isubst σ, m) := by
  simp [Ctx.tsubst, h]

theorem Ctx.tsubst_none {Γ : Ctx} {x : Var} (h : Γ x = none) : Γ.tsubst σ x = none := by
  simp [Ctx.tsubst, h]

theorem Ctx.tsubst_ext (Γ : Ctx) (x : Var) (τ : Ty) (m : Mode) :
    (Γ.ext x τ m).tsubst σ = (Γ.tsubst σ).ext x (τ.isubst σ) m := by
  funext y
  by_cases hy : y = x
  · subst hy; simp [Ctx.tsubst, Ctx.ext]
  · simp [Ctx.tsubst, Ctx.ext, hy]

theorem Ctx.isG_tsubst (Γ : Ctx) (x : Var) : (Γ.tsubst σ).isG x = Γ.isG x := by
  unfold Ctx.isG Ctx.tsubst
  cases Γ x with
  | none => rfl
  | some p => obtain ⟨τ, m⟩ := p; cases m <;> rfl

theorem Ctx.gr_tsubst {Γ : Ctx} {t : Term} : (Γ.tsubst σ).gr t ↔ Γ.gr t := by
  simp [Ctx.gr, Ctx.isG_tsubst]

theorem Ctx.grB_tsubst (Γ : Ctx) (t : Term) : (Γ.tsubst σ).grB t = Γ.grB t := by
  unfold Ctx.grB
  rw [show (Γ.tsubst σ).isG = Γ.isG from funext (Ctx.isG_tsubst Γ)]

theorem Ctx.tsubst_extL (Γ : Ctx) : ∀ zs : List (Var × Ty),
    (Γ.extL zs).tsubst σ = (Γ.tsubst σ).extL (zs.map fun z => (z.1, z.2.isubst σ))
  | [] => rfl
  | z :: zs => by
    show ((Γ.ext z.1 z.2 .u).extL zs).tsubst σ = ((Γ.tsubst σ).ext z.1 (z.2.isubst σ) .u).extL _
    rw [Ctx.tsubst_extL (Γ.ext z.1 z.2 .u) zs, Ctx.tsubst_ext]

theorem Ctx.tsubst_mark (Γ : Ctx) (xs : List Var) :
    (Γ.mark xs).tsubst σ = (Γ.tsubst σ).mark xs := by
  funext y
  cases h : Γ y with
  | none => simp [Ctx.tsubst, Ctx.mark, h]
  | some p => obtain ⟨τ, m⟩ := p; simp [Ctx.tsubst, Ctx.mark, h]

theorem Ctx.tsubst_markEq (Γ : Ctx) (t₁ t₂ : Term) :
    (Γ.markEq t₁ t₂).tsubst σ = (Γ.tsubst σ).markEq t₁ t₂ := by
  unfold Ctx.markEq
  rw [Ctx.grB_tsubst, Ctx.grB_tsubst]
  by_cases hc : (Γ.grB t₁ || Γ.grB t₂) = true
  · rw [ite_eq_left hc, ite_eq_left hc]
    exact Ctx.tsubst_mark Γ _
  · rw [ite_eq_right hc, ite_eq_right hc]

theorem Ctx.AllU.tsubst {Γ : Ctx} (h : Γ.AllU) : (Γ.tsubst σ).AllU := by
  intro x τ m hx
  unfold Ctx.tsubst at hx
  cases hΓ : Γ x with
  | none => rw [hΓ] at hx; cases hx
  | some p =>
    obtain ⟨τ₀, m₀⟩ := p
    rw [hΓ] at hx
    cases hx
    exact h x τ₀ m₀ hΓ

theorem NCtx.tsubst_some {Δ : NCtx} {n : Name} {τ : Ty} (h : Δ n = some τ) :
    Δ.tsubst σ n = some (τ.isubst σ) := by
  simp [NCtx.tsubst, h]

theorem NCtx.tsubst_none {Δ : NCtx} {n : Name} (h : Δ n = none) : Δ.tsubst σ n = none := by
  simp [NCtx.tsubst, h]

theorem NCtx.tsubst_ext (Δ : NCtx) (n : Name) (τ : Ty) :
    (Δ.ext n τ).tsubst σ = (Δ.tsubst σ).ext n (τ.isubst σ) := by
  funext k
  by_cases hk : k = n
  · subst hk; simp [NCtx.tsubst, NCtx.ext]
  · simp [NCtx.tsubst, NCtx.ext, hk]

theorem PCtx.tsubst_some {Pi : PCtx} {w : Cap} {τ : Ty} (h : Pi w = some τ) :
    Pi.tsubst σ w = some (τ.isubst σ) := by
  simp [PCtx.tsubst, h]

theorem PCtx.tsubst_none {Pi : PCtx} {w : Cap} (h : Pi w = none) : Pi.tsubst σ w = none := by
  simp [PCtx.tsubst, h]

theorem PCtx.tsubst_erase (Pi : PCtx) (w : Cap) :
    (Pi.erase w).tsubst σ = (Pi.tsubst σ).erase w := by
  funext v
  by_cases hv : v = w
  · subst hv; simp [PCtx.tsubst, PCtx.erase]
  · simp [PCtx.tsubst, PCtx.erase, hv]

theorem PCtx.tsubst_eraseL (Pi : PCtx) (ws : List Cap) :
    (Pi.eraseL ws).tsubst σ = (Pi.tsubst σ).eraseL ws := by
  funext v
  by_cases hv : v ∈ ws
  · simp [PCtx.tsubst, PCtx.eraseL, hv]
  · simp [PCtx.tsubst, PCtx.eraseL, hv]

/-- v0.13: an instance substitution on a message type acts on its parts. -/
theorem Ty.msgOf_isubst (τ : Ty) : ∀ σs : List Ty,
    (τ.msgOf σs).isubst σ = (τ.isubst σ).msgOf (σs.map (Ty.isubst σ))
  | [] => rfl
  | σ' :: σs => by
    show Ty.msg (τ.isubst σ) (Ty.isubstL σ (σ' :: σs)) = Ty.msg (τ.isubst σ) ((σ' :: σs).map (Ty.isubst σ))
    rw [Ty.isubstL_eq_map]

theorem PCtx.tsubst_ins (Pi : PCtx) (w : Cap) (τ : Ty) :
    (Pi.ins w τ).tsubst σ = (Pi.tsubst σ).ins w (τ.isubst σ) := by
  funext v
  by_cases hv : v = w
  · subst hv; simp [PCtx.tsubst, PCtx.ins]
  · simp [PCtx.tsubst, PCtx.ins, hv]

/-- v0.13: `σ` on `Π` extended by the capabilities of a receive. -/
theorem PCtx.tsubst_insL (Pi : PCtx) : ∀ ws : List (Cap × Ty),
    (Pi.insL ws).tsubst σ = (Pi.tsubst σ).insL (ws.map fun w => (w.1, w.2.isubst σ))
  | [] => rfl
  | (w, τ) :: ws => by
    show ((Pi.insL ws).ins w τ).tsubst σ = ((Pi.tsubst σ).insL (ws.map _)).ins w (τ.isubst σ)
    rw [PCtx.tsubst_ins, PCtx.tsubst_insL Pi ws]

theorem zip_map_right_eq {α β : Type} (f : β → β) : ∀ (as : List α) (bs : List β),
    (as.zip bs).map (fun p => (p.1, f p.2)) = as.zip (bs.map f)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
    show (a, f b) :: (as.zip bs).map _ = (a, f b) :: as.zip (bs.map f)
    rw [zip_map_right_eq f as bs]

theorem PCtx.Split.tsubst {Pi Pi₁ Pi₂ : PCtx} (h : Pi.Split Pi₁ Pi₂) :
    (Pi.tsubst σ).Split (Pi₁.tsubst σ) (Pi₂.tsubst σ) := by
  intro w
  rcases h w with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨by simp [PCtx.tsubst, h₁], by simp [PCtx.tsubst, h₂]⟩
  · exact Or.inr ⟨by simp [PCtx.tsubst, h₁], by simp [PCtx.tsubst, h₂]⟩

end CtxLemmas

/-! ### Lemma 10(a), terms -/

section Terms

variable {D : Decls} {σ : Inst}

theorem Decls.ConstTy.inst (hD : D.DataWF) (hσ : InstSubst D σ) {a : Const} {τ : Ty}
    (h : D.ConstTy a τ) : D.ConstTy a (τ.isubst σ) := by
  cases h with
  | int => exact .int
  | intRat => exact .intRat
  | rat hq => exact .rat hq
  | str => exact .str
  | sym ha hp hl hi =>
    rw [Ty.isubst_data]
    exact .sym ha hp (by simpa using hl) (InstSubst.instOf_map hD hσ hl hi)

theorem Decls.ConInst.inst (hD : D.DataWF) (hσ : InstSubst D σ) {g δ : Sym} {τs targs : List Ty}
    (h : D.ConInst g τs δ targs) :
    D.ConInst g (τs.map (Ty.isubst σ)) δ (targs.map (Ty.isubst σ)) := by
  obtain ⟨τ₀, πs, hg, hp, hl, hi, rfl⟩ := h
  refine ⟨τ₀, πs, hg, hp, by simpa using hl, InstSubst.instOf_map hD hσ hl hi, ?_⟩
  rw [List.map_map]
  refine List.map_congr_left (fun τ hτ => ?_)
  exact (isubst_instOf_map hl (hD g τ₀ δ πs hg hp τ hτ)).symm

/-- **Lemma 10(a), terms.** If `Γ;Δ ⊢ t : τ` then `Γσ;Δσ ⊢ t : τσ`. -/
theorem HasTy.inst (hD : D.DataWF) (hσ : InstSubst D σ) {Δ : NCtx} {Γ : Ctx} {t : Term}
    {τ : Ty} (h : HasTy D Δ Γ t τ) : HasTy D (Δ.tsubst σ) (Γ.tsubst σ) t (τ.isubst σ) := by
  induction h with
  | var h => exact .var (Ctx.tsubst_some h)
  | const h => exact .const (h.inst hD hσ)
  | @con Γ g args τs δ targs hs hl _ ih =>
    rw [Ty.isubst_data]
    refine .con (hs.inst hD hσ) (by simpa using hl) (fun p hp => ?_)
    rw [List.zip_map_right] at hp
    obtain ⟨⟨t₀, τ₀⟩, hp₀, rfl⟩ := List.mem_map.mp hp
    exact ih _ hp₀
  | chan h => exact .chan (NCtx.tsubst_some h)
  | fut h => exact .fut (NCtx.tsubst_some h)
  | sndEnd h => exact .sndEnd (NCtx.tsubst_some h)
  | rcvEnd h => exact .rcvEnd (NCtx.tsubst_some h)
  | set _ hnf ih => exact .set (fun v hv => ih v hv) (hnf.isubst hD hσ)

end Terms

/-! ### Lemma 10(a), queries, goals and processes -/

section Judgments

variable {D : Decls} {σ : Inst}

theorem Schema.inst_comp (sch : Schema) (σ' σ : Inst) :
    (sch.inst σ').inst σ = sch.inst (σ'.comp σ) := by
  simp [Schema.inst, Ty.isubst_comp]

theorem ParamTy.isubst_comp (σ' σ : Inst) (ρ : ParamTy) :
    (ρ.isubst σ').isubst σ = ρ.isubst (σ'.comp σ) := by
  cases ρ <;> simp [ParamTy.isubst, Ty.isubst_comp]

theorem HasPredSig.inst (hD : D.DataWF) (hσ : InstSubst D σ) {p : PredSym}
    {sig : List (IO × Ty)} (h : HasPredSig D p sig) : HasPredSig D (p.tsubst σ) (Schema.inst sig σ) := by
  cases p with
  | builtin b =>
    obtain ⟨sch, hb, s, hs, rfl⟩ := h
    exact ⟨sch, hb, s.comp σ, hs.comp hD hσ, Schema.inst_comp sch s σ⟩
  | user p =>
    obtain ⟨sig₀, hp, hi, rfl⟩ := h
    exact ⟨sig₀, hp, hi.comp hD hσ, Schema.inst_comp sig₀ p.inst σ⟩

theorem Decls.HasProcSig.inst (hD : D.DataWF) (hσ : InstSubst D σ) {q : Ref}
    {sig : List ParamTy} (h : D.HasProcSig q sig) :
    D.HasProcSig (q.tsubst σ) (sig.map (ParamTy.isubst σ)) := by
  obtain ⟨sig₀, hq, hi, rfl⟩ := h
  refine ⟨sig₀, hq, hi.comp hD hσ, ?_⟩
  rw [List.map_map]
  exact List.map_congr_left (fun ρ _ => ParamTy.isubst_comp q.inst σ ρ)

theorem qOuts_inst (σ : Inst) : ∀ (sig : List (IO × Ty)) (ū : List Term),
    qOuts (Schema.inst sig σ) ū = qOuts sig ū
  | [], _ => rfl
  | (m, τ) :: sig, [] => by cases m <;> rfl
  | (m, τ) :: sig, u :: ū => by
    cases m
    · exact qOuts_inst σ sig ū
    · exact congrArg (List.cons u) (qOuts_inst σ sig ū)

theorem QArgs.inst (hD : D.DataWF) (hσ : InstSubst D σ) {Δ : NCtx} {Γ : Ctx}
    {sig : List (IO × Ty)} {ū : List Term} (h : QArgs D Δ Γ sig ū) :
    QArgs D (Δ.tsubst σ) (Γ.tsubst σ) (Schema.inst sig σ) ū := by
  induction h with
  | nil => exact .nil
  | cons ht hg _ ih =>
    exact .cons (ht.inst hD hσ) (fun hm => Ctx.gr_tsubst.mpr (hg hm)) ih

/-- **Lemma 10(a), queries.** If `Γ;Δ ⊢q p(ū) ⇒ Γ₁` then
`Γσ;Δσ ⊢q p(ū) ⇒ Γ₁σ`, with `σ` applied to the instance recorded at `p`. -/
theorem Query.inst (hD : D.DataWF) (hσ : InstSubst D σ) {Δ : NCtx} {Γ Γ₁ : Ctx}
    {p : PredSym} {ū : List Term} (h : Query D Δ Γ p ū Γ₁) :
    Query D (Δ.tsubst σ) (Γ.tsubst σ) (p.tsubst σ) ū (Γ₁.tsubst σ) := by
  obtain ⟨sig, hs, ha, rfl⟩ := h
  exact ⟨Schema.inst sig σ, hs.inst hD hσ, ha.inst hD hσ, by rw [qOuts_inst, Ctx.tsubst_mark]⟩

/-- (p-agg)'s result type under an instance: `int`, `rat` and the name-free types stay
what they are (§4, *by levels*). -/
theorem AggRes.inst (hD : D.DataWF) (hσ : InstSubst D σ) {k : AggKind} {τs : List Ty} {τ : Ty}
    (h : AggRes D k τs τ) : AggRes D k (τs.map (Ty.isubst σ)) (τ.isubst σ) := by
  cases h with
  | count => exact .count
  | sumInt => exact .sumInt
  | sumRat => exact .sumRat
  | min h => exact .min (h.isubst hD hσ)
  | max h => exact .max (h.isubst hD hσ)

/-- **Lemma 10(a), pure goals.** If `O;Γ;Δ ⊢ₚ G` then `O;Γσ;Δσ ⊢ₚ Gσ`. -/
theorem PTyped.inst (hD : D.DataWF) (hσ : InstSubst D σ) {Δ : NCtx} {O : VSet} {Γ : Ctx}
    {G : Goal} (h : PTyped D Δ O Γ G) : PTyped D (Δ.tsubst σ) O (Γ.tsubst σ) (G.tsubst σ) := by
  induction h with
  | nil ho => exact .nil (fun x hx => by rw [Ctx.isG_tsubst]; exact ho x hx)
  | unify h₁ h₂ _ ih =>
    refine .unify (h₁.inst hD hσ) (h₂.inst hD hσ) ?_
    rw [← Ctx.tsubst_markEq]
    exact ih
  | call hq _ ih => exact .call (hq.inst hD hσ) ih
  | ex hx _ ih =>
    refine .ex (Ctx.tsubst_none hx) ?_
    rw [← Ctx.tsubst_ext]
    exact ih
  | neg hq hgr _ ih =>
    exact .neg (hq.inst hD hσ) (fun u hu => Ctx.gr_tsubst.mpr (hgr u hu)) ih
  | @agg O Γ Γ₁ k d zs p ū G τ hz hnd hq hgr hgz hres hd _ ih =>
    have hfst : (zs.map fun z => (z.1, z.2.isubst σ)).map Prod.fst = zs.map Prod.fst := by
      rw [List.map_map]; rfl
    have hsnd : (zs.map fun z => (z.1, z.2.isubst σ)).map Prod.snd =
        (zs.map Prod.snd).map (Ty.isubst σ) := by
      rw [List.map_map, List.map_map]; rfl
    refine .agg (τ := τ.isubst σ) (Γ₁ := Γ₁.tsubst σ) (fun z hz' => ?_) (by rw [hfst]; exact hnd)
      ?_ (fun x hx hn => ?_) (fun z hz' => ?_) ?_ (hd.inst hD hσ) ?_
    · obtain ⟨z₀, hz₀, rfl⟩ := List.mem_map.mp hz'
      exact Ctx.tsubst_none (hz z₀ hz₀)
    · rw [← Ctx.tsubst_extL]; exact hq.inst hD hσ
    · rw [Ctx.isG_tsubst]; exact hgr x hx (by rwa [hfst] at hn)
    · obtain ⟨z₀, hz₀, rfl⟩ := List.mem_map.mp hz'
      rw [Ctx.isG_tsubst]; exact hgz z₀ hz₀
    · rw [hsnd]; exact hres.inst hD hσ
    · rw [← Ctx.tsubst_mark]; exact ih

theorem PArgs.inst (hD : D.DataWF) (hσ : InstSubst D σ) {Δ : NCtx} {Γ : Ctx}
    {sig : List ParamTy} {es : List Actual} (h : PArgs D Δ Γ sig es) :
    PArgs D (Δ.tsubst σ) (Γ.tsubst σ) (sig.map (ParamTy.isubst σ)) es := by
  induction h with
  | nil => exact .nil
  | val ht hg _ ih =>
    exact .val (ht.inst hD hσ) (fun hm => Ctx.gr_tsubst.mpr (hg hm)) ih
  | prom _ ih => exact .prom ih

theorem pOuts_inst (σ : Inst) : ∀ (sig : List ParamTy) (es : List Actual),
    pOuts (sig.map (ParamTy.isubst σ)) es = pOuts sig es
  | [], _ => rfl
  | ρ :: sig, [] => by
    cases ρ with
    | val m τ => cases m <;> rfl
    | prom τ => rfl
  | ρ :: sig, e :: es => by
    cases ρ with
    | val m τ =>
      cases m <;> cases e
      · exact pOuts_inst σ sig es
      · exact pOuts_inst σ sig es
      · exact congrArg (List.cons _) (pOuts_inst σ sig es)
      · exact pOuts_inst σ sig es
    | prom τ => cases e <;> exact pOuts_inst σ sig es

theorem pCaps_inst (σ : Inst) : ∀ (sig : List ParamTy) (es : List Actual),
    pCaps (sig.map (ParamTy.isubst σ)) es = (pCaps sig es).map (fun p => (p.1, p.2.isubst σ))
  | [], _ => rfl
  | ρ :: sig, [] => by cases ρ <;> rfl
  | ρ :: sig, e :: es => by
    cases ρ with
    | val m τ => cases e <;> exact pCaps_inst σ sig es
    | prom τ =>
      cases e
      · exact pCaps_inst σ sig es
      · exact congrArg (List.cons _) (pCaps_inst σ sig es)

theorem pCaps_inst_fst (σ : Inst) (sig : List ParamTy) (es : List Actual) :
    (pCaps (sig.map (ParamTy.isubst σ)) es).map Prod.fst = (pCaps sig es).map Prod.fst := by
  rw [pCaps_inst, List.map_map]
  rfl

theorem AllInputs.inst {sig : List ParamTy} (h : AllInputs sig) :
    AllInputs (sig.map (ParamTy.isubst σ)) := by
  intro m τ hm
  obtain ⟨ρ, hρ, e⟩ := List.mem_map.mp hm
  cases ρ with
  | val m₀ τ₀ =>
    simp only [ParamTy.isubst, ParamTy.val.injEq] at e
    obtain ⟨rfl, -⟩ := e
    exact h m₀ τ₀ hρ
  | prom τ₀ => simp [ParamTy.isubst] at e

theorem GpuEligible.inst {p : PredSym} (h : GpuEligible D p) : GpuEligible D (p.tsubst σ) := by
  cases p with
  | builtin _ => exact h
  | user _ => exact h

/-- A payload that is no message type stays one under an instance whose values are none. -/
theorem Ty.NotMsg.isubst {τ : Ty} (h : τ.NotMsg) {σ : Inst} (hσm : σ.NoMsg) :
    (τ.isubst σ).NotMsg := by
  intro a b e
  cases τ with
  | param π => exact hσm π a b (by simpa [Ty.isubst] using e)
  | msg a' b' => exact h a' b' rfl
  | _ => simp [Ty.isubst] at e

/-- **Lemma 10(a), processes.** If `O;Γ;Δ;Π ⊢ P` then `O;Γσ;Δσ;Πσ ⊢ Pσ`, for an instance
whose values are value types (no message types, v0.13). -/
theorem Typed.inst (hD : D.DataWF) (hσ : InstSubst D σ) (hσm : σ.NoMsg) {O : VSet} {Γ : Ctx}
    {Δ : NCtx} {Pi : PCtx} {P : Proc} (h : Typed D O Γ Δ Pi P) :
    Typed D O (Γ.tsubst σ) (Δ.tsubst σ) (Pi.tsubst σ) (P.tsubst σ) := by
  induction h with
  | nil ho hpi =>
    exact .nil (fun x hx => by rw [Ctx.isG_tsubst]; exact ho x hx)
      (fun w => PCtx.tsubst_none (hpi w))
  | send hk gk ht gt _ ih =>
    exact .send (hk.inst hD hσ) (Ctx.gr_tsubst.mpr gk) (ht.inst hD hσ) (Ctx.gr_tsubst.mpr gt) ih
  | recv hk gk hx hpx hτm _ ih =>
    refine .recv (hk.inst hD hσ) (Ctx.gr_tsubst.mpr gk) (Ctx.tsubst_none hx)
      (PCtx.tsubst_none hpx) (hτm.isubst hσm) ?_
    rw [← Ctx.tsubst_ext]
    exact ih
  | unify h₁ h₂ _ ih =>
    refine .unify (h₁.inst hD hσ) (h₂.inst hD hσ) ?_
    rw [← Ctx.tsubst_markEq]
    exact ih
  | bind hw ht gt _ ih =>
    refine .bind (PCtx.tsubst_some hw) (ht.inst hD hσ) (Ctx.gr_tsubst.mpr gt) ?_
    rw [← PCtx.tsubst_erase]
    exact ih
  | wait hk gk hx hpx _ ih =>
    refine .wait (hk.inst hD hσ) (Ctx.gr_tsubst.mpr gk) (Ctx.tsubst_none hx)
      (PCtx.tsubst_none hpx) ?_
    rw [← Ctx.tsubst_ext]
    exact ih
  | @call Γ Δ Pi q sig es P hq ha hnd hcaps _ ih =>
    refine .call (hq.inst hD hσ) (ha.inst hD hσ) ?_ ?_ ?_
    · rw [pCaps_inst_fst]
      exact hnd
    · intro w τ hm
      rw [pCaps_inst] at hm
      obtain ⟨⟨w₀, τ₀⟩, hm₀, e⟩ := List.mem_map.mp hm
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact PCtx.tsubst_some (hcaps w₀ τ₀ hm₀)
    · rw [pOuts_inst, pCaps_inst_fst, ← Ctx.tsubst_mark, ← PCtx.tsubst_eraseL]
      exact ih
  | @spawn Γ Δ Pi q sig es P hq hin ha hnd hcaps _ ih =>
    refine .spawn (hq.inst hD hσ) hin.inst (ha.inst hD hσ) ?_ ?_ ?_
    · rw [pCaps_inst_fst]
      exact hnd
    · intro w τ hm
      rw [pCaps_inst] at hm
      obtain ⟨⟨w₀, τ₀⟩, hm₀, e⟩ := List.mem_map.mp hm
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact PCtx.tsubst_some (hcaps w₀ τ₀ hm₀)
    · rw [pCaps_inst_fst, ← PCtx.tsubst_eraseL]
      exact ih
  | once hq _ ih => exact .once (hq.inst hD hσ) ih
  | ite hq _ _ ih₁ ih₂ => exact .ite (hq.inst hD hσ) ih₁ ih₂
  | all hq ht gt hd hnf hgpu _ ih =>
    refine .all (hq.inst hD hσ) (ht.inst hD hσ) (Ctx.gr_tsubst.mpr gt) (hd.inst hD hσ)
      (hnf.isubst hD hσ) (fun hk => (hgpu hk).inst) ?_
    rw [← Ctx.tsubst_mark]
    exact ih
  | par hs _ _ ih₁ ih₂ => exact .par hs.tsubst ih₁ ih₂
  | @newc Γ Δ Pi c τ κ P hc _ ih =>
    refine .newc (NCtx.tsubst_none hc) ?_
    have e := NCtx.tsubst_ext (σ := σ) Δ c (.ch τ)
    rw [Ty.isubst_ch] at e
    rw [← e]
    exact ih
  | @newf Γ Δ Pi φ τ P hφ hpφ _ ih =>
    refine .newf (NCtx.tsubst_none hφ) (PCtx.tsubst_none hpφ) ?_
    have e := NCtx.tsubst_ext (σ := σ) Δ φ (.fut τ)
    rw [Ty.isubst_fut] at e
    rw [← e, ← PCtx.tsubst_ins]
    exact ih
  | ex hx hpx _ ih =>
    refine .ex (Ctx.tsubst_none hx) (PCtx.tsubst_none hpx) ?_
    rw [← Ctx.tsubst_ext]
    exact ih
  | @sendc Γ Δ Pi k t τ σs ws P hk gk ht gt hnd hlen hcaps _ ih =>
    refine .sendc (τ := τ.isubst σ) (σs := σs.map (Ty.isubst σ)) ?_ (Ctx.gr_tsubst.mpr gk)
      (ht.inst hD hσ) (Ctx.gr_tsubst.mpr gt) hnd (by rw [List.length_map]; exact hlen) ?_ ?_
    · rcases hk with hk | hk
      · have := hk.inst hD hσ
        rw [Ty.isubst_ch, Ty.msgOf_isubst] at this
        exact Or.inl this
      · have := hk.inst hD hσ
        rw [Ty.isubst_snd, Ty.msgOf_isubst] at this
        exact Or.inr this
    · intro w σ' hm
      rw [← zip_map_right_eq] at hm
      obtain ⟨⟨w₀, σ₀⟩, hm₀, e⟩ := List.mem_map.mp hm
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact PCtx.tsubst_some (hcaps w₀ σ₀ hm₀)
    · rw [← PCtx.tsubst_eraseL]
      exact ih
  | @recvc Γ Δ Pi k x ys τ σs P hk gk hx hpx hys hnd hlen hτm _ ih =>
    refine .recvc (τ := τ.isubst σ) (σs := σs.map (Ty.isubst σ)) ?_ (Ctx.gr_tsubst.mpr gk)
      (Ctx.tsubst_none hx) (PCtx.tsubst_none hpx)
      (fun y hy => ⟨Ctx.tsubst_none (hys y hy).1, PCtx.tsubst_none (hys y hy).2⟩) hnd
      (by rw [List.length_map]; exact hlen) (hτm.isubst hσm) ?_
    · rcases hk with hk | hk
      · have := hk.inst hD hσ
        rw [Ty.isubst_ch, Ty.msgOf_isubst] at this
        exact Or.inl this
      · have := hk.inst hD hσ
        rw [Ty.isubst_rcv, Ty.msgOf_isubst] at this
        exact Or.inr this
    · rw [← Ctx.tsubst_ext, ← zip_map_right_eq, ← PCtx.tsubst_insL]
      exact ih
  | @on Γ Δ Pi k x ys τ σs P Q hk gk hx hpx hys hnd hlen hτm _ _ ih₁ ih₂ =>
    refine .on (τ := τ.isubst σ) (σs := σs.map (Ty.isubst σ)) ?_ (Ctx.gr_tsubst.mpr gk)
      (Ctx.tsubst_none hx) (PCtx.tsubst_none hpx)
      (fun y hy => ⟨Ctx.tsubst_none (hys y hy).1, PCtx.tsubst_none (hys y hy).2⟩) hnd
      (by rw [List.length_map]; exact hlen) (hτm.isubst hσm) ?_ ih₂
    · rcases hk with hk | hk
      · have := hk.inst hD hσ
        rw [Ty.isubst_ch, Ty.msgOf_isubst] at this
        exact Or.inl this
      · have := hk.inst hD hσ
        rw [Ty.isubst_rcv, Ty.msgOf_isubst] at this
        exact Or.inr this
    · rw [← Ctx.tsubst_ext, ← zip_map_right_eq, ← PCtx.tsubst_insL]
      exact ih₁
  | @group Γ Δ Pi w q sig es P hq hin ha hnd hcaps hw hpw _ ih =>
    refine .group (hq.inst hD hσ) hin.inst (ha.inst hD hσ) ?_ ?_ ?_ ?_ ?_
    · rw [pCaps_inst_fst]
      exact hnd
    · intro w' τ hm
      rw [pCaps_inst] at hm
      obtain ⟨⟨w₀, τ₀⟩, hm₀, e⟩ := List.mem_map.mp hm
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact PCtx.tsubst_some (hcaps w₀ τ₀ hm₀)
    · rw [pCaps_inst_fst]
      exact hw
    · exact PCtx.tsubst_some hpw
    · rw [pCaps_inst_fst, ← PCtx.tsubst_eraseL]
      exact ih
  | @newce Γ Δ Pi c cp cm μ κ P hc hcp hcm h₁ h₂ h₃ _ ih =>
    refine .newce (NCtx.tsubst_none hc) (NCtx.tsubst_none hcp) (NCtx.tsubst_none hcm) h₁ h₂ h₃ ?_
    rw [NCtx.tsubst_ext, NCtx.tsubst_ext, NCtx.tsubst_ext] at ih
    exact ih

end Judgments

/-! ### Clauses at an instance -/

section Clauses

variable {D : Decls} {σ : Inst}

theorem qparamCtx_inst (σ : Inst) : ∀ (sig : List (IO × Ty)) (ys : List Var),
    qparamCtx (Schema.inst sig σ) ys = (qparamCtx sig ys).tsubst σ
  | [], _ => rfl
  | (m, τ) :: sig, [] => rfl
  | (m, τ) :: sig, y :: ys => by
    show (qparamCtx (Schema.inst sig σ) ys).ext y (τ.isubst σ) _ =
      ((qparamCtx sig ys).ext y τ _).tsubst σ
    rw [qparamCtx_inst σ sig ys, Ctx.tsubst_ext]

theorem qparamObl_inst (σ : Inst) : ∀ (sig : List (IO × Ty)) (ys : List Var),
    qparamObl (Schema.inst sig σ) ys = qparamObl sig ys
  | [], _ => rfl
  | (m, τ) :: sig, [] => by cases m <;> rfl
  | (m, τ) :: sig, y :: ys => by
    cases m
    · exact qparamObl_inst σ sig ys
    · show (fun x => x = y ∨ qparamObl (Schema.inst sig σ) ys x) = (fun x => x = y ∨ qparamObl sig ys x)
      rw [qparamObl_inst σ sig ys]

theorem paramCtx_inst (σ : Inst) : ∀ (sig : List ParamTy) (ys : List Var),
    paramCtx (sig.map (ParamTy.isubst σ)) ys = (paramCtx sig ys).tsubst σ
  | [], _ => rfl
  | ρ :: sig, [] => by cases ρ <;> rfl
  | .val m τ :: sig, y :: ys => by
    show (paramCtx (sig.map (ParamTy.isubst σ)) ys).ext y (τ.isubst σ) _ =
      ((paramCtx sig ys).ext y τ _).tsubst σ
    rw [paramCtx_inst σ sig ys, Ctx.tsubst_ext]
  | .prom τ :: sig, y :: ys => paramCtx_inst σ sig ys

theorem paramObl_inst (σ : Inst) : ∀ (sig : List ParamTy) (ys : List Var),
    paramObl (sig.map (ParamTy.isubst σ)) ys = paramObl sig ys
  | [], _ => rfl
  | ρ :: sig, [] => by
    cases ρ with
    | val m τ => cases m <;> rfl
    | prom τ => rfl
  | .val .out τ :: sig, y :: ys => by
    show (fun x => x = y ∨ paramObl (sig.map (ParamTy.isubst σ)) ys x) =
      (fun x => x = y ∨ paramObl sig ys x)
    rw [paramObl_inst σ sig ys]
  | .val .inp τ :: sig, y :: ys => paramObl_inst σ sig ys
  | .prom τ :: sig, y :: ys => paramObl_inst σ sig ys

theorem paramProm_inst (σ : Inst) : ∀ (sig : List ParamTy) (ys : List Var),
    paramProm (sig.map (ParamTy.isubst σ)) ys = (paramProm sig ys).tsubst σ
  | [], _ => rfl
  | ρ :: sig, [] => by cases ρ <;> rfl
  | .val m τ :: sig, y :: ys => paramProm_inst σ sig ys
  | .prom τ :: sig, y :: ys => by
    show (paramProm (sig.map (ParamTy.isubst σ)) ys).ins (.pvar y) (τ.isubst σ) =
      ((paramProm sig ys).ins (.pvar y) τ).tsubst σ
    rw [paramProm_inst σ sig ys, PCtx.tsubst_ins]

theorem Proc.seq_tsubst (σ : Inst) : ∀ {P : Proc}, P.Seq → (P.tsubst σ).Seq
  | .nil, _ => trivial
  | .act _ P, h => Proc.seq_tsubst σ (P := P) h
  | .ite _ _ P Q, h => ⟨Proc.seq_tsubst σ (P := P) h.1, Proc.seq_tsubst σ (P := Q) h.2⟩
  | .par _ _, h => h.elim
  | .newc _ _ _ P, h => Proc.seq_tsubst σ (P := P) h
  | .newf _ _ P, h => Proc.seq_tsubst σ (P := P) h
  | .ex _ _ P, h => Proc.seq_tsubst σ (P := P) h
  | .recvc _ _ _ P, h => Proc.seq_tsubst σ (P := P) h
  | .on _ _ _ P Q, h => ⟨Proc.seq_tsubst σ (P := P) h.1, Proc.seq_tsubst σ (P := Q) h.2⟩
  | .newce _ _ _ _ _ P, h => Proc.seq_tsubst σ (P := P) h

theorem NCtx.tsubst_of_closed {Δ : NCtx} (h : ∀ n τ, Δ n = some τ → τ.Closed) :
    Δ.tsubst σ = Δ := by
  funext n
  unfold NCtx.tsubst
  cases hn : Δ n with
  | none => rfl
  | some τ => simp [(h n τ hn).isubst_eq σ]

/-- **Lemma 10(a), pure clauses.** A pure clause that is well-typed and
well-moded with the parameters of its signature is so at every instance:
`Gσ` is well-typed against `m̄τ̄σ`. -/
theorem PureClauseOk.inst (hD : D.DataWF) (hσ : InstSubst D σ) {sig : List (IO × Ty)}
    {ys : List Var} {G : Goal} (h : PureClauseOk D sig ys G) :
    PureClauseOk D (Schema.inst sig σ) ys (G.tsubst σ) where
  arity := by rw [h.arity]; simp [Schema.inst]
  linear := h.linear
  typed := by
    rw [qparamCtx_inst, qparamObl_inst]
    have := h.typed.inst hD hσ
    rwa [NCtx.tsubst_empty] at this

/-- **Lemma 10(a), procedure clauses.** A procedure clause that is well-typed
with the parameters of its signature is well-typed at every instance, the
payload types of `Ext` being closed. -/
theorem ProcClauseOk.inst (hD : D.DataWF) (hE : D.ExtClosed) (hσ : InstSubst D σ)
    (hσm : σ.NoMsg) {sig : List ParamTy} {ys : List Var} {B : Proc} (h : ProcClauseOk D sig ys B) :
    ProcClauseOk D (sig.map (ParamTy.isubst σ)) ys (B.tsubst σ) where
  arity := by rw [h.arity]; simp
  linear := h.linear
  seq := Proc.seq_tsubst σ h.seq
  typed := by
    rw [paramCtx_inst, paramObl_inst, paramProm_inst]
    have := h.typed.inst hD hσ hσm
    rwa [NCtx.tsubst_of_closed hE] at this

end Clauses

/-! ### R26 by Lemma 10(a)

The fixture of `RegressionTP.lean` satisfies `DataWF`, the second clause of
`len` is well-typed with its parameter `α`, and so, by `PureClauseOk.inst`,
its variant at `α ↦ ch(int)` is well-typed: the fact that R26 checks by a
direct derivation (`R26.variant_typed`). -/

section R26Check

open Fx FxD FxT

theorem FxT.dt_wf : Dt.DataWF := by
  intro g τs δ πs hg hp τ hτ π hπ
  have hg' : (if g = "cons" then some ([Ty.param α, listTy (.param α)], "list") else none) =
      some (τs, δ) := hg
  by_cases hgc : g = "cons"
  · rw [ite_eq_left hgc] at hg'
    cases hg'
    have hp' : some [α] = some πs := hp
    cases hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl <;> simpa [Ty.params, Ty.paramsL, listTy] using hπ
  · rw [ite_eq_right hgc] at hg'
    cases hg'

/-- The second clause of `len`, with its parameter `α`, is a well-typed pure
clause of `len : +list(α) × −int`. -/
theorem FxT.len₂_ok : PureClauseOk Dt lenSig [lv, nv] lenBody₂ where
  arity := rfl
  linear := by decide
  typed := by
    refine .ex rfl (.ex rfl (.unify (τ := listTy (.param α)) (.var (m := .g) rfl)
      (cons_ty (.var (m := .u) rfl) (.var (m := .u) rfl)) (.ex rfl ?_)))
    refine .call ⟨lenSig, HasPredSig.plain rfl,
      .cons (.var (m := .g) rfl) (fun _ x hx => ?_)
        (.cons (.var (m := .u) rfl) (fun h => by cases h) .nil), rfl⟩ ?_
    · simp [Term.vars] at hx
      subst hx
      rfl
    refine .call ⟨addSchema, ⟨addSchema, rfl, Inst.id, InstSubst.id Dt, (Schema.inst_id _).symm⟩,
      .cons (.var (m := .g) rfl) (fun _ x hx => ?_)
        (.cons (.const .int) (fun _ x hx => by simp [lit, Term.vars] at hx)
          (.cons (.var (m := .u) rfl) (fun h => by cases h) .nil)), rfl⟩ ?_
    · simp [Term.vars] at hx
      subst hx
      rfl
    refine .nil ?_
    intro x hx
    rcases hx with (((h | h) | h) | h) | h
    · subst h; rfl
    · exact h.elim
    · subst h; rfl
    · subst h; rfl
    · subst h; rfl

/-- R26 by Lemma 10(a). -/
example : PureClauseOk Dt (Schema.inst lenSig R26.σc) [lv, nv] (lenBody₂.tsubst R26.σc) :=
  len₂_ok.inst dt_wf R26.σc_ok

end R26Check

end StreamLog
