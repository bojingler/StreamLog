/-
StreamLog v0.13.14, §3.3: **a task has only one step, up to names**.

In two states that are the same up to renaming, corresponding tasks can only take corresponding steps: the labels are the same, and the
states after them are the same up to renaming again (`Rule13.mates`). Two things are left open, and are no matter of names: the value of an input,
and R-SEND against R-SEND-GONE, which are both possible on a channel that is abandoned but occurs somewhere (§3.3).

So who wants to see every run has to try each task once in each state, and may take states that are the same up to renaming as one.
-/
import StreamLog.Change13
import StreamLog.SearchNames

namespace StreamLog

/-! ### Promise variables are bound -/

theorem PArgs.pvs {D : Decls} {Δ : NCtx} {Γ : Ctx} {sig : List ParamTy} {es : List Actual} (h : PArgs D Δ Γ sig es) :
    ∀ y, y ∈ es.flatMap Actual.pvs → ∃ τ, (Cap.pvar y, τ) ∈ pCaps sig es := by
  induction h with
  | nil => intro y hy; cases hy
  | val _ _ _ ih =>
    intro y hy
    rw [List.flatMap_cons] at hy
    rcases List.mem_append.mp hy with hy | hy
    · cases hy
    · obtain ⟨τ, h'⟩ := ih y hy; exact ⟨τ, by simp only [pCaps]; exact h'⟩
  | @prom τ sig w es _ ih =>
    intro y hy
    rw [List.flatMap_cons] at hy
    rcases List.mem_append.mp hy with hy | hy
    · cases w with
      | fut φ => cases hy
      | pvar z => cases List.mem_singleton.mp hy; exact ⟨τ, by simp only [pCaps]; exact List.mem_cons_self⟩
    · obtain ⟨τ', h'⟩ := ih y hy; exact ⟨τ', by simp only [pCaps]; exact List.mem_cons_of_mem _ h'⟩

theorem Cap.eq_of_mem_pvs {w : Cap} {y : Var} (h : y ∈ w.pvs) : w = .pvar y := by
  cases w with
  | fut φ => cases h
  | pvar z => cases List.mem_singleton.mp h; rfl

/-- **A promise variable of a typed process is in its promise context, or a receive of the process binds it.** -/
theorem Typed.pvs_bound {D : Decls} {O : VSet} {Γ : Ctx} {Δ : NCtx} {Pi : PCtx} {P : Proc} (h : Typed D O Γ Δ Pi P) :
    ∀ y, y ∈ P.pvs → Pi (.pvar y) ≠ none ∨ y ∈ P.bv := by
  have bva : ∀ {a : Action} {P : Proc} {y : Var}, y ∈ P.bv → y ∈ (Proc.act a P).bv := fun h => by simp [Proc.bv, h]
  induction h with
  | nil _ _ => intro y hy; cases hy
  | send _ _ _ _ _ ih | recv _ _ _ _ _ _ ih | unify _ _ _ ih | wait _ _ _ _ _ ih | once _ _ ih | all _ _ _ _ _ _ _ ih =>
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · cases hy
    · exact (ih y hy).imp id bva
  | bind hw _ _ _ ih =>
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · rw [Cap.eq_of_mem_pvs hy] at hw; exact .inl (by rw [hw]; exact Option.some_ne_none _)
    · exact (ih y hy).imp PCtx.erase_ne_none bva
  | call _ ha _ hcaps _ ih | spawn _ _ ha _ hcaps _ ih =>
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨τ, h'⟩ := ha.pvs y hy; exact .inl (by rw [hcaps _ _ h']; exact Option.some_ne_none _)
    · exact (ih y hy).imp PCtx.eraseL_ne_none bva
  | ite _ _ _ ih₁ ih₂ =>
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact (ih₁ y hy).imp id (List.mem_append_left _)
    · exact (ih₂ y hy).imp id (List.mem_append_right _)
  | par hs _ _ ih₁ ih₂ =>
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · refine (ih₁ y hy).imp (fun h' => ?_) (List.mem_append_left _)
      rcases hs (.pvar y) with ⟨e, _⟩ | ⟨_, e⟩
      · exact absurd e h'
      · rw [← e]; exact h'
    · refine (ih₂ y hy).imp (fun h' => ?_) (List.mem_append_right _)
      rcases hs (.pvar y) with ⟨_, e⟩ | ⟨e, _⟩
      · rw [← e]; exact h'
      · exact absurd e h'
  | newc _ _ ih => exact ih
  | newce _ _ _ _ _ _ _ ih => exact ih
  | newf _ _ _ ih =>
    intro y hy
    refine (ih y hy).imp (fun h' => ?_) id
    rwa [PCtx.ins_other _ (fun e' => by cases e')] at h'
  | ex _ _ _ ih => intro y hy; exact (ih y hy).imp id (List.mem_cons_of_mem _)
  | sendc _ _ _ _ _ hlen hcaps _ ih =>
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · obtain ⟨w, hw, hy⟩ := List.mem_flatMap.mp hy
      obtain ⟨σ, hz⟩ := exists_mem_zip_left' hw hlen
      rw [Cap.eq_of_mem_pvs hy] at hz
      exact .inl (by rw [hcaps _ _ hz]; exact Option.some_ne_none _)
    · exact (ih y hy).imp PCtx.eraseL_ne_none bva
  | @recvc Γ Δ Pi k x ys τ σs P _ _ _ _ _ _ _ _ _ ih =>
    intro y hy
    rcases ih y hy with h' | h'
    · cases hq : PCtx.insL _ _ (Cap.pvar y) with
      | none => exact absurd hq h'
      | some τ =>
        rcases PCtx.insL_some hq with h'' | h''
        · rw [List.zip_map_left] at h''
          obtain ⟨⟨z, σ⟩, hz, e⟩ := List.mem_map.mp h''
          simp only [Prod.map, Prod.mk.injEq, Cap.pvar.injEq] at e
          cases e.1
          exact .inr (List.mem_cons_of_mem _ (List.mem_append_left _ (List.of_mem_zip hz).1))
        · exact .inl (by rw [h'']; exact Option.some_ne_none _)
    · exact .inr (List.mem_cons_of_mem _ (List.mem_append_right _ h'))
  | @on Γ Δ Pi k x ys τ σs P Q _ _ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · rcases ih₁ y hy with h' | h'
      · cases hq : PCtx.insL _ _ (Cap.pvar y) with
        | none => exact absurd hq h'
        | some τ =>
          rcases PCtx.insL_some hq with h'' | h''
          · rw [List.zip_map_left] at h''
            obtain ⟨⟨z, σ⟩, hz, e⟩ := List.mem_map.mp h''
            simp only [Prod.map, Prod.mk.injEq, Cap.pvar.injEq] at e
            cases e.1
            exact .inr (List.mem_cons_of_mem _ (List.mem_append_left _ (List.of_mem_zip hz).1))
          · exact .inl (by rw [h'']; exact Option.some_ne_none _)
      · exact .inr (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ h')))
    · exact (ih₂ y hy).imp id (fun h' => List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ h')))
  | group _ _ ha _ hcaps _ hw _ ih =>
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · rcases List.mem_append.mp hy with hy | hy
      · rw [Cap.eq_of_mem_pvs hy] at hw; exact .inl (by rw [hw]; exact Option.some_ne_none _)
      · obtain ⟨τ, h'⟩ := ha.pvs y hy; exact .inl (by rw [hcaps _ _ h']; exact Option.some_ne_none _)
    · exact (ih y hy).imp PCtx.eraseL_ne_none bva

/-- In a task of a well-typed state a receive of the task binds it. -/
theorem WTW13U.pvs_bv {P : Program} {Δ : NCtx} {S : State13} {Pis : Ident → PCtx} (h : WTW13U P Δ S Pis) {i : Ident} {t : Task}
    (hi : S.T i = some t) {y : Var} (hy : y ∈ t.proc.pvs) : y ∈ t.proc.bv := by
  obtain ⟨Γ, _, hty⟩ := (h.tasks i t hi).proc
  exact (hty.pvs_bound y hy).resolve_left (fun hn => hn (h.pvar i y))

/-! ### The parts of a step -/

/-- A process is the same up to variables and binders, its free names renamed by `ν`. -/
def Proc.Same (ν : Ren) (Q Q' : Proc) : Prop := ∃ ρ β : Ren, (∀ n, n ∈ Q.fn → β.f n = ν.f n) ∧ Q' = Q.ren ρ β

theorem Proc.Same.task {ν : Ren} {Q Q' : Proc} (h : Q.Same ν Q') : Task.Same ν ⟨Q, .run⟩ ⟨Q', .run⟩ := by
  obtain ⟨ρ, β, h₁, h₂⟩ := h
  exact ⟨ρ, β, h₁, h₂, trivial⟩

/-- What a step of one task leaves is the same up to `ν`: the futures, the channels and the task. -/
structure Mates (ν : Ren) (Φ₁ : FStore) (M₁ : Name → Option MBox) (t₁ : Task) (Φ₂ : FStore) (M₂ : Name → Option MBox) (t₂ : Task) :
    Prop where
  Φ : ∀ φ, Φ₂ (ν.f φ) = (Φ₁ φ).map (FutVal.ren ν)
  M : ∀ c, M₂ (ν.f c) = (M₁ c).map (MBox.ren ν)
  t : t₁.Same ν t₂

/-- A store changed at one place, and the other at the place that corresponds. -/
theorem setAt_mates {α β : Type} {ν : Ren} {f : Nat → Option α} {g : Nat → Option β} {r : α → β} (h : ∀ n, g (ν.f n) = (f n).map r)
    (c : Nat) (x : Option α) : ∀ n, setAt g (ν.f c) (x.map r) (ν.f n) = (setAt f c x n).map r := by
  intro n
  unfold setAt
  by_cases e : n = c
  · subst e; rw [ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right (fun e' => e (ν.f_inj e')), ite_eq_right e, h n]

/-- A bijection that differs from `ν` at `x`, where it is `y`, and at what `ν` takes to `y`. -/
theorem Ren.set_one (ν : Ren) (x y : Nat) : ∃ ν' : Ren, ν'.f x = y ∧ ∀ n, n ≠ x → ν.f n ≠ y → ν'.f n = ν.f n :=
  ⟨ν.comp (Ren.swap (ν.f x) y), Ren.swap_left _ _, fun _ h₁ h₂ => Ren.swap_other (fun e => h₁ (ν.f_inj e)) h₂⟩

/-- Closes the cases of a step whose rule asks for another form of process. -/
local macro "no_view" : tactic => `(tactic| first
  | (exfalso; simp only [Proc.sendView, Proc.recvView, reduceCtorEq] at *; done)
  | (exfalso; rename_i hq; cases hq; done)
  | skip)

section Local

variable {P : Program} {Δ Δ' : NCtx} {S S' : State13} {Pis Pis' : Ident → PCtx} {d : Maps} {o o' : Name → Prop}

/-- What is known of the two states. -/
structure Twins (P : Program) (Δ Δ' : NCtx) (S S' : State13) (Pis Pis' : Ident → PCtx) (d : Maps) : Prop where
  ok : P.Ok
  left : WTW13U P Δ S Pis
  right : WTW13U P Δ' S' Pis'
  iso : Iso P.D d S S'
  external : P.D.ExtExternal

/-- What two steps of corresponding tasks have to give. `ν` is `d.ν` on what was allocated before. -/
def AgreeStep (P : Program) (d : Maps) (S : State13) (ℓ ℓ' : Label13) (Φ₁ : FStore) (M₁ : Name → Option MBox) (t₁ : Task) (Φ₂ : FStore)
    (M₂ : Name → Option MBox) (t₂ : Task) : Prop :=
  ℓ' = ℓ ∧ ∃ ν : Ren, (∀ n, Alloc13 P S n → ν.f n = d.ν.f n) ∧ Mates ν Φ₁ M₁ t₁ Φ₂ M₂ t₂

/-- The case in which nothing is made: `ν` stays, and the stores do. -/
theorem Twins.still (H : Twins P Δ Δ' S S' Pis Pis' d) {ℓ : Label13} {t₁ t₂ : Task} (ht : t₁.Same d.ν t₂) :
    AgreeStep P d S ℓ ℓ S.Φ S.M t₁ S'.Φ S'.M t₂ :=
  ⟨rfl, d.ν, fun _ _ => rfl, H.iso.Φ, H.iso.M, ht⟩

/-- New names, one of each state after the other. -/
theorem Twins.fresh (H : Twins P Δ Δ' S S' Pis Pis' d) {c c' : Name} (hc : Unalloc13 P S c) (hc' : Unalloc13 P S' c') :
    ∃ ν : Ren, ν.f c = c' ∧ ∀ n, Alloc13 P S n → ν.f n = d.ν.f n := by
  obtain ⟨ν, h₁, h₂⟩ := Ren.set_one d.ν c c'
  refine ⟨ν, h₁, fun n hn => h₂ n (fun e => unalloc_iff.mp hc (e ▸ hn)) (fun e => unalloc_iff.mp hc' ?_)⟩
  rw [← e]; exact H.iso.alloc hn

/-- (R-NEWC), (R-NEWF) and (R-NEWC) with ends. -/
theorem Twins.newc (H : Twins P Δ Δ' S S' Pis Pis' d) {i : Ident} {c : Name} {τ : Ty} {κ : Nat} {Q : Proc} {t' t₂ : Task} {ℓ' : Label13}
    {Φ₂ : FStore} {M₂ : Name → Option MBox} (hi : S.T i = some ⟨.newc c τ κ Q, .run⟩) (ht : Task.Same d.ν ⟨.newc c τ κ Q, .run⟩ t')
    (hc : Unalloc13 P S c) (h₂ : LStep13 P S' o' t' ℓ' Φ₂ M₂ t₂) :
    AgreeStep P d S .tau ℓ' S.Φ (setAt S.M c (some ⟨[], κ, none, none⟩)) ⟨Q, .run⟩ Φ₂ M₂ t₂ := by
  obtain ⟨ρ, β, hβ, hp, hs⟩ := ht
  obtain ⟨Q', s'⟩ := t'
  cases s' <;> first | exact hs.elim | skip
  have hp : Q' = .newc (β.f c) τ κ (Q.ren ρ β) := hp
  subst hp
  cases h₂ <;> no_view
  rename_i hc' _
  obtain ⟨ν, h₁, h₂⟩ := H.fresh hc hc'
  have h := H.iso.change (H.left.tidy H.ok) h₂
  refine ⟨rfl, ν, h₂, h.Φ, ?_, ?_⟩
  · rw [← h₁]; exact setAt_mates h.M c (some ⟨[], κ, none, none⟩)
  · refine Proc.Same.task ⟨ρ, β, fun n hn => ?_, rfl⟩
    by_cases e : n = c
    · rw [e, h₁]
    · have hn' : n ∈ (Proc.newc c τ κ Q).fn := by simp [Proc.fn, hn, e]
      rw [hβ n hn', h₂ n ((H.left.tidy H.ok).fn i _ hi n hn')]

theorem Twins.newf (H : Twins P Δ Δ' S S' Pis Pis' d) {i : Ident} {c : Name} {τ : Ty} {Q : Proc} {t' t₂ : Task} {ℓ' : Label13}
    {Φ₂ : FStore} {M₂ : Name → Option MBox} (hi : S.T i = some ⟨.newf c τ Q, .run⟩) (ht : Task.Same d.ν ⟨.newf c τ Q, .run⟩ t')
    (hc : Unalloc13 P S c) (h₂ : LStep13 P S' o' t' ℓ' Φ₂ M₂ t₂) :
    AgreeStep P d S .tau ℓ' (setAt S.Φ c (some .unbound)) S.M ⟨Q, .run⟩ Φ₂ M₂ t₂ := by
  obtain ⟨ρ, β, hβ, hp, hs⟩ := ht
  obtain ⟨Q', s'⟩ := t'
  cases s' <;> first | exact hs.elim | skip
  have hp : Q' = .newf (β.f c) τ (Q.ren ρ β) := hp
  subst hp
  cases h₂ <;> no_view
  rename_i hc' _
  obtain ⟨ν, h₁, h₂⟩ := H.fresh hc hc'
  have h := H.iso.change (H.left.tidy H.ok) h₂
  refine ⟨rfl, ν, h₂, ?_, h.M, ?_⟩
  · rw [← h₁]; exact setAt_mates h.Φ c (some .unbound)
  · refine Proc.Same.task ⟨ρ, β, fun n hn => ?_, rfl⟩
    by_cases e : n = c
    · rw [e, h₁]
    · have hn' : n ∈ (Proc.newf c τ Q).fn := by simp [Proc.fn, hn, e]
      rw [hβ n hn', h₂ n ((H.left.tidy H.ok).fn i _ hi n hn')]

theorem Twins.newce (H : Twins P Δ Δ' S S' Pis Pis' d) {i : Ident} {c cp cm : Name} {τ : Ty} {κ : Nat} {Q : Proc} {t' t₂ : Task}
    {ℓ' : Label13} {Φ₂ : FStore} {M₂ : Name → Option MBox} (hi : S.T i = some ⟨.newce c cp cm τ κ Q, .run⟩)
    (ht : Task.Same d.ν ⟨.newce c cp cm τ κ Q, .run⟩ t') (hc : Unalloc13 P S c) (hcp : Unalloc13 P S cp) (hcm : Unalloc13 P S cm)
    (e₁ : c ≠ cp) (e₂ : c ≠ cm) (e₃ : cp ≠ cm) (h₂ : LStep13 P S' o' t' ℓ' Φ₂ M₂ t₂) :
    AgreeStep P d S .tau ℓ' S.Φ (setAt S.M c (some ⟨[], κ, none, some (cp, cm)⟩)) ⟨Q, .run⟩ Φ₂ M₂ t₂ := by
  obtain ⟨ρ, β, hβ, hp, hs⟩ := ht
  obtain ⟨Q', s'⟩ := t'
  cases s' <;> first | exact hs.elim | skip
  have hp : Q' = .newce (β.f c) (β.f cp) (β.f cm) τ κ (Q.ren ρ β) := hp
  subst hp
  cases h₂ <;> no_view
  rename_i hc' _ hcp' _ e₁' hcm' _ e₂' e₃'
  obtain ⟨ν₁, a₁, b₁⟩ := H.fresh hc hc'
  obtain ⟨ν₂, a₂, b₂⟩ := Ren.set_one ν₁ cp (β.f cp)
  obtain ⟨ν, a₃, b₃⟩ := Ren.set_one ν₂ cm (β.f cm)
  have un : ∀ {n x y : Name}, Alloc13 P S n → Unalloc13 P S x → n ≠ x := fun hn hx e => unalloc_iff.mp hx (e ▸ hn)
  have un' : ∀ {n y : Name}, Alloc13 P S n → Unalloc13 P S' y → d.ν.f n ≠ y := fun hn hy e =>
    unalloc_iff.mp hy (e ▸ H.iso.alloc hn)
  have k₂ : ∀ n, Alloc13 P S n → ν₂.f n = d.ν.f n := fun n hn => by
    rw [b₂ n (un (y := 0) hn hcp) (by rw [b₁ n hn]; exact un' hn hcp'), b₁ n hn]
  have k : ∀ n, Alloc13 P S n → ν.f n = d.ν.f n := fun n hn => by
    rw [b₃ n (un (y := 0) hn hcm) (by rw [k₂ n hn]; exact un' hn hcm'), k₂ n hn]
  have v₂ : ν₂.f c = β.f c := by rw [b₂ c e₁ (by rw [a₁]; exact e₁'), a₁]
  have vc : ν.f c = β.f c := by rw [b₃ c e₂ (by rw [v₂]; exact e₂'), v₂]
  have vp : ν.f cp = β.f cp := by rw [b₃ cp e₃ (by rw [a₂]; exact e₃'), a₂]
  have h := H.iso.change (H.left.tidy H.ok) k
  refine ⟨rfl, ν, k, h.Φ, ?_, ?_⟩
  · rw [← vc, ← vp, ← a₃]; exact setAt_mates h.M c (some ⟨[], κ, none, some (cp, cm)⟩)
  · refine Proc.Same.task ⟨ρ, β, fun n hn => ?_, rfl⟩
    by_cases e : n = c ∨ n = cp ∨ n = cm
    · rcases e with e | e | e
      · rw [e, vc]
      · rw [e, vp]
      · rw [e, a₃]
    · simp only [not_or] at e
      have hn' : n ∈ (Proc.newce c cp cm τ κ Q).fn := by simp [Proc.fn, hn, e]
      rw [hβ n hn', k n ((H.left.tidy H.ok).fn i _ hi n hn')]

/-! ### A task's renaming, and its process -/

theorem Twins.alloc_fn (H : Twins P Δ Δ' S S' Pis Pis' d) {i : Ident} {t : Task} (hi : S.T i = some t) {n : Name}
    (hn : n ∈ t.proc.fn) : Alloc13 P S n := (H.left.tidy H.ok).fn i t hi n hn

/-- The renaming of a task, chosen to be `ν` on the names `N`. -/
theorem Twins.pick (H : Twins P Δ Δ' S S' Pis Pis' d) {i j : Ident} {t t' : Task} (hi : S.T i = some t) (hi' : S'.T j = some t')
    (ht : t.Same d.ν t') (N : List Name) (hN : ∀ n, n ∈ N → Alloc13 P S n) :
    ∃ ρ β : Ren, (∀ n, n ∈ t.proc.fn ∨ n ∈ N → β.f n = d.ν.f n) ∧ t'.proc = t.proc.ren ρ β ∧ t.st.Same ρ d.ν t'.st :=
  ht.choose N (fun _ hb hf => H.left.bn_unalloc hi hb (H.alloc_fn hi hf)) (fun b hb hn => H.left.bn_unalloc hi hb (hN b hn))
    (fun _ hb n hn e => H.right.bn_unalloc hi' hb (e ▸ H.iso.alloc (hN n hn)))

/-- What is left of a process after its first action, if its renaming is that of the whole. -/
theorem Proc.Same.rest {ν ρ β : Ren} {Q Q₁ : Proc} (hβ : ∀ n, n ∈ Q.fn → β.f n = ν.f n) (hs : ∀ n, n ∈ Q₁.fn → n ∈ Q.fn) :
    Q₁.Same ν (Q₁.ren ρ β) := ⟨ρ, β, fun n hn => hβ n (hs n hn), rfl⟩

/-- A value has no variables, and its names are renamed by `ν`. -/
theorem Term.ren_value {v : Term} {ρ β ν : Ren} (hv : v.vars = []) (hn : ∀ n, n ∈ v.names → β.f n = ν.f n) :
    v.ren Ren.id ν = v.ren ρ β :=
  Term.ren_congr₂ v (fun x hx => by rw [hv] at hx; cases hx) (fun n hn' => (hn n hn').symm)

/-- A value put for a variable, in both processes. -/
theorem Proc.subst_value {ρ β ν : Ren} {x : Var} {v : Term} (Q : Proc) (hv : v.vars = []) (hn : ∀ n, n ∈ v.names → β.f n = ν.f n) :
    (Q.ren ρ β).subst (Subst.single (ρ.f x) (v.ren Ren.id ν)) = (Q.subst (Subst.single x v)).ren ρ β := by
  refine Proc.subst_ren₂ Q (fun _ _ => rfl) (fun _ _ => rfl) (fun y _ => ?_)
  rw [Term.ren_value (ρ := ρ) hv hn]
  by_cases e : y = x
  · subst e; simp [Subst.app, Subst.single]
  · have e' : ¬ ρ.f y = ρ.f x := fun h => e (ρ.f_inj h)
    simp [Subst.app, Subst.single, e, e', Term.ren]

/-- The free names of a process with a value put into it. -/
theorem fn_subst_single {Q : Proc} {x : Var} {v : Term} {n : Name} (h : n ∈ (Q.subst (Subst.single x v)).fn) : n ∈ Q.fn ∨ n ∈ v.names :=
  (Proc.fn_subst Q _ h).imp id single_rng

theorem HasTy.value {D : Decls} {Δ : NCtx} {v : Term} {τ : Ty} (h : HasTy D Δ Ctx.empty v τ) : v.vars = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun x hx => h.vars_dom x hx rfl

/-! ### The views of a renamed process -/

theorem Proc.sendView_ren₂ (ρ β : Ren) (Q : Proc) :
    (Q.ren ρ β).sendView = Q.sendView.map (fun p => (p.1.ren ρ β, p.2.1.ren ρ β, p.2.2.1.map (Cap.ren ρ β), p.2.2.2.ren ρ β)) := by
  cases Q with
  | act a Q => cases a <;> rfl
  | _ => rfl

theorem Proc.recvView_ren₂ (ρ β : Ren) (Q : Proc) :
    (Q.ren ρ β).recvView = Q.recvView.map (fun p => (p.1.ren ρ β, ρ.f p.2.1, p.2.2.1.map ρ.f, p.2.2.2.ren ρ β)) := by
  cases Q with
  | act a Q => cases a <;> rfl
  | _ => rfl

theorem Proc.sendView_rest {Q₀ Q : Proc} {k t : Term} {ws : List Cap} (h : Q₀.sendView = some (k, t, ws, Q)) :
    (∀ n, n ∈ k.names → n ∈ Q₀.fn) ∧ (∀ n, n ∈ t.names → n ∈ Q₀.fn) ∧ (∀ n, n ∈ Cap.namesL ws → n ∈ Q₀.fn) ∧ ∀ n, n ∈ Q.fn → n ∈ Q₀.fn := by
  unfold Proc.sendView at h
  split at h <;> cases h
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> intro n hn <;> first | (cases hn; done) | simp [Proc.fn, Action.names, hn]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> intro n hn <;> simp [Proc.fn, Action.names, hn]

theorem Proc.recvView_rest {Q₀ Q : Proc} {k : Term} {x : Var} {ys : List Var} (h : Q₀.recvView = some (k, x, ys, Q)) :
    (∀ n, n ∈ k.names → n ∈ Q₀.fn) ∧ ∀ n, n ∈ Q.fn → n ∈ Q₀.fn := by
  unfold Proc.recvView at h
  split at h <;> cases h
  · refine ⟨?_, ?_⟩ <;> intro n hn <;> simp [Proc.fn, Action.names, hn]
  · refine ⟨?_, ?_⟩ <;> intro n hn <;> simp [Proc.fn, hn]

/-! ### Which channel a name means -/

/-- No two channels have a common end. -/
def State13.EndsApart (S : State13) : Prop :=
  ∀ c₁ c₂ mb₁ mb₂ n, S.M c₁ = some mb₁ → S.M c₂ = some mb₂ → mb₁.HasEnd n → mb₂.HasEnd n → c₁ = c₂

theorem MBox.HasEnd.ren {ν : Ren} {mb : MBox} {n : Name} (h : mb.HasEnd n) : (mb.ren ν).HasEnd (ν.f n) := by
  obtain ⟨cp, cm, e, h⟩ := h
  exact ⟨_, _, ends_ren e, h.imp (congrArg _) (congrArg _)⟩

theorem MBox.Base.ren {ν : Ren} {mb : MBox} {c k : Name} (h : mb.Base c k) : (mb.ren ν).Base (ν.f c) (ν.f k) :=
  h.imp (congrArg _) MBox.HasEnd.ren

/-- In a well-typed state a name is the channel itself or an end, not both, and of one channel only. -/
theorem base_unique {S : State13} (h : WTW13U P Δ S Pis) (he : S.EndsApart) {c₁ c₂ k : Name} {mb₁ mb₂ : MBox} (h₁ : S.M c₁ = some mb₁)
    (h₂ : S.M c₂ = some mb₂) (b₁ : mb₁.Base c₁ k) (b₂ : mb₂.Base c₂ k) : c₁ = c₂ := by
  have key : ∀ {c c' : Name} {mb mb' : MBox}, S.M c = some mb → S.M c' = some mb' → mb'.HasEnd c → False := by
    intro c c' mb mb' hc hc' ⟨cp, cm, e, hk⟩
    obtain ⟨τ, σs, hΔ, _⟩ := h.mbox c mb hc
    obtain ⟨τ', σs', _, _, hends, _⟩ := h.mbox c' mb' hc'
    obtain ⟨e₁, e₂⟩ := hends cp cm e
    rcases hk with rfl | rfl
    · rw [hΔ] at e₁; cases e₁
    · rw [hΔ] at e₂; cases e₂
  rcases b₁ with b₁ | b₁ <;> rcases b₂ with b₂ | b₂
  · rw [← b₁, ← b₂]
  · subst b₁; exact (key h₁ h₂ b₂).elim
  · subst b₂; exact (key h₂ h₁ b₁).elim
  · exact he c₁ c₂ mb₁ mb₂ k h₁ h₂ b₁ b₂

/-- No channel of `Ext` is a channel of the state, or an end of one. -/
theorem base_not_ext {S : State13} (hP : P.Ok) (h : WTW13U P Δ S Pis) {c k : Name} {mb : MBox} (hc : S.M c = some mb) (hk : mb.Base c k) :
    P.D.ext k = none := by
  refine Classical.byContradiction fun hn => ?_
  obtain ⟨_, h₂, h₃⟩ := (h.namesOk hP).ext k hn
  rcases hk with rfl | hk
  · rw [hc] at h₂; cases h₂
  · exact h₃ ⟨c, mb, hc, hk⟩

/-! ### The steps of each form of process -/

theorem Proc.views_apart {Q : Proc} {a b} (h₁ : Q.sendView = some a) (h₂ : Q.recvView = some b) : False := by
  cases Q with
  | act x Q => cases x <;> first | (cases h₁; done) | (cases h₂; done)
  | _ => cases h₁

theorem QForm.no_send {Q : Proc} {p : PredSym} {ū : List Term} {ot : Option Term} (h : QForm Q p ū ot) {a} (h₁ : Q.sendView = some a) :
    False := by cases h <;> cases h₁

theorem QForm.no_recv {Q : Proc} {p : PredSym} {ū : List Term} {ot : Option Term} (h : QForm Q p ū ot) {a} (h₁ : Q.recvView = some a) :
    False := by cases h <;> cases h₁

/-- What a task can do that stands at a send. -/
theorem LStep13.of_send {S : State13} {Q₀ Q : Proc} {k t : Term} {ws : List Cap} {ℓ : Label13} {Φ : FStore} {M : Name → Option MBox}
    {t₂ : Task} (h : LStep13 P S o ⟨Q₀, .run⟩ ℓ Φ M t₂) (hv : Q₀.sendView = some (k, t, ws, Q)) :
    (∃ kn c φs mb, k = .name kn ∧ S.M c = some mb ∧ mb.SendPos c kn ∧ mb.q.length < mb.κ ∧ ws = φs.map Cap.fut ∧ t.vars = [] ∧
      ℓ = .tau ∧ Φ = S.Φ ∧ M = setAt S.M c (some { mb with q := mb.q ++ [⟨t, φs⟩] }) ∧ t₂ = ⟨Q, .run⟩) ∨
    (∃ kn c mb, k = .name kn ∧ S.M c = some mb ∧ mb.Base c kn ∧ mb.q.length = mb.κ ∧
      ℓ = .tau ∧ Φ = S.Φ ∧ M = S.M ∧ t₂ = ⟨Q₀, .blk c⟩) ∨
    (∃ c, k = .name c ∧ ws = [] ∧ P.D.ext c ≠ none ∧ t.vars = [] ∧ ℓ = .out c t ∧ Φ = S.Φ ∧ M = S.M ∧ t₂ = ⟨Q, .run⟩) := by
  cases h with
  | send hv' hc hk hr _ ht hw => rw [hv] at hv'; cases hv'; exact .inl ⟨_, _, _, _, rfl, hc, hk, hr, hw, ht, rfl, rfl, rfl, rfl⟩
  | sendBlk hv' hc hk hr _ => rw [hv] at hv'; cases hv'; exact .inr (.inl ⟨_, _, _, rfl, hc, hk, hr, rfl, rfl, rfl, rfl⟩)
  | out hv' he ht => rw [hv] at hv'; cases hv'; exact .inr (.inr ⟨_, rfl, rfl, he, ht, rfl, rfl, rfl, rfl⟩)
  | recv hv' => exact (Proc.views_apart hv hv').elim
  | recvEmpty hv' => exact (Proc.views_apart hv hv').elim
  | inp hv' => exact (Proc.views_apart hv hv').elim
  | query hq => exact (hq.no_send hv).elim
  | _ => cases hv

/-- What a task can do that stands at a receive. -/
theorem LStep13.of_recv {S : State13} {Q₀ Q : Proc} {k : Term} {x : Var} {ys : List Var} {ℓ : Label13} {Φ : FStore}
    {M : Name → Option MBox} {t₂ : Task} (h : LStep13 P S o ⟨Q₀, .run⟩ ℓ Φ M t₂) (hv : Q₀.recvView = some (k, x, ys, Q)) :
    (∃ kn c mb m q, k = .name kn ∧ S.M c = some mb ∧ mb.RecvPos c kn ∧ mb.q = m :: q ∧
      ℓ = .tau ∧ Φ = S.Φ ∧ M = setAt S.M c (some { mb with q := q }) ∧ t₂ = ⟨recvCont x ys m Q, .run⟩) ∨
    (∃ kn c mb, k = .name kn ∧ S.M c = some mb ∧ mb.Base c kn ∧ mb.q = [] ∧ ℓ = .tau ∧ Φ = S.Φ ∧ M = S.M ∧ t₂ = ⟨Q₀, .waitc c⟩) ∨
    (∃ c v, ℓ = .inp c v) := by
  cases h with
  | send hv' => exact (Proc.views_apart hv' hv).elim
  | sendBlk hv' => exact (Proc.views_apart hv' hv).elim
  | out hv' => exact (Proc.views_apart hv' hv).elim
  | recv hv' hc hk hq => rw [hv] at hv'; cases hv'; exact .inl ⟨_, _, _, _, _, rfl, hc, hk, hq, rfl, rfl, rfl, rfl⟩
  | recvEmpty hv' hc hk hq _ => rw [hv] at hv'; cases hv'; exact .inr (.inl ⟨_, _, _, rfl, hc, hk, hq, rfl, rfl, rfl, rfl⟩)
  | inp hv' => exact .inr (.inr ⟨_, _, rfl⟩)
  | query hq => exact (hq.no_recv hv).elim
  | _ => cases hv

/-- The same for `on`. -/
theorem LStep13.of_on {S : State13} {Q₁ Q₂ : Proc} {k : Term} {x : Var} {ys : List Var} {ℓ : Label13} {Φ : FStore}
    {M : Name → Option MBox} {t₂ : Task} (h : LStep13 P S o ⟨.on k x ys Q₁ Q₂, .run⟩ ℓ Φ M t₂) :
    (∃ kn c mb m q, k = .name kn ∧ S.M c = some mb ∧ mb.RecvPos c kn ∧ mb.q = m :: q ∧
      ℓ = .tau ∧ Φ = S.Φ ∧ M = setAt S.M c (some { mb with q := q }) ∧ t₂ = ⟨recvCont x ys m Q₁, .run⟩) ∨
    (∃ kn c mb, k = .name kn ∧ S.M c = some mb ∧ mb.Base c kn ∧ mb.q = [] ∧ ¬ Closed S c ∧
      ℓ = .tau ∧ Φ = S.Φ ∧ M = S.M ∧ t₂ = ⟨.on k x ys Q₁ Q₂, .waitc c⟩) ∨
    (∃ kn c mb, k = .name kn ∧ S.M c = some mb ∧ mb.Base c kn ∧ mb.q = [] ∧ Closed S c ∧
      ℓ = .tau ∧ Φ = S.Φ ∧ M = S.M ∧ t₂ = ⟨Q₂, .run⟩) ∨
    (∃ c v, ℓ = .inp c v) := by
  cases h with
  | onRecv hc hk hq => exact .inl ⟨_, _, _, _, _, rfl, hc, hk, hq, rfl, rfl, rfl, rfl⟩
  | onEmpty hc hk hq hn => exact .inr (.inl ⟨_, _, _, rfl, hc, hk, hq, hn, rfl, rfl, rfl, rfl⟩)
  | onEnd hc hk hq hn _ => exact .inr (.inr (.inl ⟨_, _, _, rfl, hc, hk, hq, hn, rfl, rfl, rfl, rfl⟩))
  | onIn => exact .inr (.inr (.inr ⟨_, _, rfl⟩))
  | send hv | sendBlk hv | out hv => cases hv
  | recv hv | recvEmpty hv | inp hv => cases hv
  | query hq => cases hq

/-! ### Sends -/

/-- The two states, with no two channels that have a common end. -/
structure Twins' (P : Program) (Δ Δ' : NCtx) (S S' : State13) (Pis Pis' : Ident → PCtx) (d : Maps) : Prop extends
    Twins P Δ Δ' S S' Pis Pis' d where
  endsL : S.EndsApart
  endsR : S'.EndsApart

/-- The channel that a name of a task means is the same in both states. -/
theorem Twins'.channel (H : Twins' P Δ Δ' S S' Pis Pis' d) {c c' k : Name} {mb mb' : MBox} (hc : S.M c = some mb) (hk : mb.Base c k)
    (hc' : S'.M c' = some mb') (hk' : mb'.Base c' (d.ν.f k)) : c' = d.ν.f c ∧ mb' = mb.ren d.ν := by
  have h₁ := H.iso.M_some hc
  have e := base_unique H.right H.endsR hc' h₁ hk' hk.ren
  subst e
  rw [h₁] at hc'
  exact ⟨rfl, (Option.some.inj hc').symm⟩

theorem Cap.map_fut_ren (ρ β : Ren) (φs : List Name) : (φs.map Cap.fut).map (Cap.ren ρ β) = (φs.map β.f).map Cap.fut := by
  rw [List.map_map, List.map_map]; rfl

theorem Cap.map_fut_inj {φs ψs : List Name} (h : φs.map Cap.fut = ψs.map Cap.fut) : φs = ψs := by
  rw [← namesL_map_fut φs, h, namesL_map_fut]

theorem Option.map_eq_some_of {α β : Type} {f : α → β} {o : Option α} {a : α} (h : o = some a) : o.map f = some (f a) := by rw [h]; rfl

/-- What a task sends on a channel of `Ext` has no names (§1.2). -/
theorem Twins.out_names (H : Twins P Δ Δ' S S' Pis Pis' d) {i : Ident} {Q₀ Q : Proc} {c : Name} {t : Term} {ws : List Cap}
    (hi : S.T i = some ⟨Q₀, .run⟩) (hv : Q₀.sendView = some (.name c, t, ws, Q)) (he : P.D.ext c ≠ none) : t.names = [] := by
  obtain ⟨Γ, _, hty⟩ := (H.left.tasks i _ hi).proc
  have hty : Typed P.D VSet.empty Γ Δ (Pis i) Q₀ := hty
  obtain ⟨τ, σs, hk, ht, _⟩ := hty.sendView_inv hv
  obtain ⟨σ, hσ⟩ := Option.ne_none_iff_exists'.mp he
  have hΔ := H.left.agree c σ hσ
  rcases hk with hk | hk
  · cases hk with
    | chan hk =>
      rw [hΔ] at hk
      cases hk
      have hfree := (H.external c _ hσ).1
      cases σs with
      | nil => exact ht.names_nameFree hfree
      | cons _ _ => exact (hfree .msg).elim
  · obtain ⟨τ', rfl⟩ := H.ok.extCh c σ hσ
    cases hk with
    | sndEnd hk => rw [hΔ] at hk; cases hk

/-- (R-SEND), (R-SEND-BLK), (R-OUT). -/
theorem Twins'.send (H : Twins' P Δ Δ' S S' Pis Pis' d) {i j : Ident} {Q₀ Q : Proc} {k t : Term} {ws : List Cap} {t' t₁ t₂ : Task}
    {ℓ ℓ' : Label13} {Φ₁ Φ₂ : FStore} {M₁ M₂ : Name → Option MBox} (hi : S.T i = some ⟨Q₀, .run⟩) (hi' : S'.T j = some t')
    (ht : Task.Same d.ν ⟨Q₀, .run⟩ t') (hv : Q₀.sendView = some (k, t, ws, Q)) (h₁ : LStep13 P S o ⟨Q₀, .run⟩ ℓ Φ₁ M₁ t₁)
    (h₂ : LStep13 P S' o' t' ℓ' Φ₂ M₂ t₂) : AgreeStep P d S ℓ ℓ' Φ₁ M₁ t₁ Φ₂ M₂ t₂ := by
  obtain ⟨ρ, β, hβ, hp, hs⟩ := ht
  obtain ⟨Q', s'⟩ := t'
  cases s' <;> first | exact hs.elim | skip
  have hp : Q' = Q₀.ren ρ β := hp
  subst hp
  obtain ⟨n₁, n₂, n₃, n₄⟩ := Proc.sendView_rest hv
  have hv' : (Q₀.ren ρ β).sendView = some (k.ren ρ β, t.ren ρ β, ws.map (Cap.ren ρ β), Q.ren ρ β) := by
    rw [Proc.sendView_ren₂, hv]; rfl
  have rest : Task.Same d.ν ⟨Q, .run⟩ ⟨Q.ren ρ β, .run⟩ := (Proc.Same.rest (Q := Q₀) hβ n₄).task
  have name : ∀ {kn kn' : Name}, k = .name kn → k.ren ρ β = .name kn' → kn' = d.ν.f kn := by
    intro kn kn' e e'
    subst e
    have e' : Term.name (β.f kn) = .name kn' := e'
    rw [← hβ kn (n₁ kn (by simp [Term.names]))]
    exact (Term.name.inj e').symm
  rcases h₁.of_send hv with ⟨kn, c, φs, mb, e, hc, hk, hr, hw, hg, rfl, rfl, rfl, rfl⟩ | ⟨kn, c, mb, e, hc, hk, hr, rfl, rfl, rfl, rfl⟩ |
    ⟨c, e, hw, he, hg, rfl, rfl, rfl, rfl⟩ <;>
  rcases h₂.of_send hv' with ⟨kn', c', φs', mb', e', hc', hk', hr', hw', hg', rfl, rfl, rfl, rfl⟩ |
    ⟨kn', c', mb', e', hc', hk', hr', rfl, rfl, rfl, rfl⟩ | ⟨c', e', hw', he', hg', rfl, rfl, rfl, rfl⟩ <;>
  have en := name e e' <;> subst en
  · -- both send
    obtain ⟨rfl, rfl⟩ := H.channel hc hk.base hc' hk'.base
    have ew : φs' = φs.map d.ν.f := by
      subst hw
      rw [Cap.map_fut_ren] at hw'
      rw [← Cap.map_fut_inj hw']
      exact List.map_congr_left (fun n hn => hβ n (n₃ n (by rw [namesL_map_fut]; exact hn)))
    have et : t.ren ρ β = t.ren Ren.id d.ν := (Term.ren_value hg (fun n hn => hβ n (n₂ n hn))).symm
    refine ⟨rfl, d.ν, fun _ _ => rfl, H.iso.Φ, ?_, rest⟩
    have := setAt_mates (r := MBox.ren d.ν) H.iso.M c (some { mb with q := mb.q ++ [⟨t, φs⟩] })
    have e₃ : (some { mb with q := mb.q ++ [⟨t, φs⟩] }).map (MBox.ren d.ν) =
        some { mb.ren d.ν with q := (mb.ren d.ν).q ++ [⟨t.ren ρ β, φs'⟩] } := by
      rw [et, ew]
      simp only [Option.map_some, MBox.ren, List.map_append, List.map_cons, List.map_nil, Msg.ren]
    rw [e₃] at this
    exact this
  · obtain ⟨rfl, rfl⟩ := H.channel hc hk.base hc' hk'
    rw [MBox.ren] at hr'
    simp only [List.length_map] at hr'
    omega
  · exact absurd (by rw [← H.iso.symm.ext _ he', d.inv_ν] at he'; exact base_not_ext H.ok H.left hc hk.base) (by
      have := H.iso.symm.ext _ he'; rw [d.inv_ν] at this; rw [← this] at he'; exact he')
  · obtain ⟨rfl, rfl⟩ := H.channel hc hk hc' hk'.base
    rw [MBox.ren] at hr'
    simp only [List.length_map] at hr'
    omega
  · obtain ⟨rfl, rfl⟩ := H.channel hc hk hc' hk'
    exact H.still ⟨ρ, β, hβ, rfl, rfl⟩
  · exact absurd (base_not_ext H.ok H.left hc hk) (by
      have := H.iso.symm.ext _ he'; rw [d.inv_ν] at this; rw [← this] at he'; exact he')
  · exact absurd (base_not_ext H.ok H.right hc' hk'.base) (by rw [H.iso.ext _ he]; exact he)
  · exact absurd (base_not_ext H.ok H.right hc' hk') (by rw [H.iso.ext _ he]; exact he)
  · have hn := H.out_names hi (by rw [hv, e]) he
    have et : t.ren ρ β = t := by
      rw [Term.ren_congr₂ (ρ' := Ren.id) (ν' := Ren.id) t (fun x hx => by rw [hg] at hx; cases hx) (fun n hn' => by rw [hn] at hn'; cases hn'),
        Term.ren_id]
    rw [H.iso.ext c he, et]
    exact H.still rest

/-! ### Receives -/

theorem CapSubst.zipL_ren₂ {ρ β : Ren} : ∀ (ys : List Var) (ws : List Cap) (y : Var),
    CapSubst.zipL (ys.map ρ.f) (ws.map (Cap.ren ρ β)) (ρ.f y) = (CapSubst.zipL ys ws y).map (Cap.ren ρ β)
  | [], _, _ => by simp [CapSubst.zipL]
  | _ :: _, [], _ => by simp [CapSubst.zipL]
  | z :: ys, w :: ws, y => by
    simp only [List.map_cons, CapSubst.zipL]
    by_cases e : y = z
    · subst e; rw [ite_eq_left rfl, ite_eq_left rfl]; rfl
    · rw [ite_eq_right (fun e' => e (ρ.f_inj e')), ite_eq_right e]; exact CapSubst.zipL_ren₂ ys ws y

/-- The continuation of a receive, in both processes. -/
theorem recvCont_ren₂ {ρ β ν : Ren} {x : Var} {ys : List Var} {m : Msg} (Q : Proc) (hv : m.v.vars = [])
    (hn : ∀ n, n ∈ m.v.names ++ m.caps → β.f n = ν.f n) :
    recvCont (ρ.f x) (ys.map ρ.f) (m.ren ν) (Q.ren ρ β) = (recvCont x ys m Q).ren ρ β := by
  unfold recvCont
  have h₁ := Proc.subst_value (ρ := ρ) (β := β) (ν := ν) (x := x) Q hv (fun n h => hn n (List.mem_append_left _ h))
  have h₂ : (m.ren ν).caps.map Cap.fut = (m.caps.map Cap.fut).map (Cap.ren ρ β) := by
    rw [Cap.map_fut_ren]
    exact congrArg (List.map Cap.fut) (List.map_congr_left (fun n h => (hn n (List.mem_append_right _ h)).symm))
  rw [h₂, show (m.ren ν).v = m.v.ren Ren.id ν from rfl, h₁]
  exact Proc.csubst_ren₂ _ (CapSubst.zipL_ren₂ ys _)

theorem Twins.recv_same (H : Twins P Δ Δ' S S' Pis Pis' d) {c : Name} {mb : MBox} {m : Msg} {q : List Msg} (hc : S.M c = some mb)
    (hq : mb.q = m :: q) : m.v.vars = [] ∧ ∀ n, n ∈ m.v.names ++ m.caps → Alloc13 P S n := by
  have hm : m ∈ mb.q := by rw [hq]; exact List.mem_cons_self
  obtain ⟨_, _, _, _, _, h⟩ := H.left.mbox c mb hc
  exact ⟨(h m hm).1.value, (H.left.tidy H.ok).msg c mb m hc hm⟩

/-- The first message taken, in both states. -/
theorem Twins.taken (H : Twins P Δ Δ' S S' Pis Pis' d) {c : Name} {mb : MBox} {m m' : Msg} {q q' : List Msg} (hq : mb.q = m :: q)
    (hq' : (mb.ren d.ν).q = m' :: q') : m' = m.ren d.ν ∧
      ∀ n, setAt S'.M (d.ν.f c) (some { mb.ren d.ν with q := q' }) (d.ν.f n) = (setAt S.M c (some { mb with q := q }) n).map (MBox.ren d.ν) := by
  have hq' : mb.q.map (Msg.ren d.ν) = m' :: q' := hq'
  rw [hq, List.map_cons] at hq'
  cases hq'
  exact ⟨rfl, setAt_mates (r := MBox.ren d.ν) H.iso.M c (some { mb with q := q })⟩

/-- (R-RECV), (R-RECV-EMPTY); an input is left out. -/
theorem Twins'.recv (H : Twins' P Δ Δ' S S' Pis Pis' d) {i j : Ident} {Q₀ Q : Proc} {k : Term} {x : Var} {ys : List Var} {t' t₁ t₂ : Task}
    {ℓ ℓ' : Label13} {Φ₁ Φ₂ : FStore} {M₁ M₂ : Name → Option MBox} (hi : S.T i = some ⟨Q₀, .run⟩) (hi' : S'.T j = some t')
    (ht : Task.Same d.ν ⟨Q₀, .run⟩ t') (hv : Q₀.recvView = some (k, x, ys, Q)) (h₁ : LStep13 P S o ⟨Q₀, .run⟩ ℓ Φ₁ M₁ t₁)
    (h₂ : LStep13 P S' o' t' ℓ' Φ₂ M₂ t₂) (hin : ∀ c v, ℓ ≠ .inp c v) (hin' : ∀ c v, ℓ' ≠ .inp c v) :
    AgreeStep P d S ℓ ℓ' Φ₁ M₁ t₁ Φ₂ M₂ t₂ := by
  obtain ⟨n₁, n₂⟩ := Proc.recvView_rest hv
  rcases h₁.of_recv hv with ⟨kn, c, mb, m, q, e, hc, hk, hq, rfl, rfl, rfl, rfl⟩ | ⟨kn, c, mb, e, hc, hk, hq, rfl, rfl, rfl, rfl⟩ |
    ⟨c, v, rfl⟩
  · obtain ⟨hmv, hmn⟩ := H.toTwins.recv_same hc hq
    obtain ⟨ρ, β, hβ, hp, hs⟩ := H.toTwins.pick hi hi' ht (m.v.names ++ m.caps) hmn
    obtain ⟨Q', s'⟩ := t'
    cases s' <;> first | exact hs.elim | skip
    have hp : Q' = Q₀.ren ρ β := hp
    subst hp
    have hv' : (Q₀.ren ρ β).recvView = some (k.ren ρ β, ρ.f x, ys.map ρ.f, Q.ren ρ β) := by rw [Proc.recvView_ren₂, hv]; rfl
    subst e
    have ek : β.f kn = d.ν.f kn := hβ kn (.inl (n₁ kn (by simp [Term.names])))
    rcases h₂.of_recv hv' with ⟨kn', c', mb', m', q', e', hc', hk', hq', rfl, rfl, rfl, rfl⟩ |
      ⟨kn', c', mb', e', hc', hk', hq', rfl, rfl, rfl, rfl⟩ | ⟨c', v', rfl⟩
    · have e' : Term.name (β.f kn) = .name kn' := e'
      cases e'
      rw [ek] at hk'
      obtain ⟨rfl, rfl⟩ := H.channel hc hk.base hc' hk'.base
      obtain ⟨rfl, hM⟩ := H.toTwins.taken (c := c) hq hq'
      refine ⟨rfl, d.ν, fun _ _ => rfl, H.iso.Φ, hM, ?_⟩
      rw [recvCont_ren₂ (ν := d.ν) Q hmv (fun n hn => hβ n (.inr hn))]
      refine Proc.Same.task ⟨ρ, β, fun n hn => ?_, rfl⟩
      exact hβ n ((fn_recvCont hn).imp (n₂ n) id)
    · have e' : Term.name (β.f kn) = .name kn' := e'
      cases e'
      rw [ek] at hk'
      obtain ⟨rfl, rfl⟩ := H.channel hc hk.base hc' hk'
      rw [show (mb.ren d.ν).q = mb.q.map (Msg.ren d.ν) from rfl, hq] at hq'
      cases hq'
    · exact (hin' _ _ rfl).elim
  · obtain ⟨ρ, β, hβ, hp, hs⟩ := ht
    obtain ⟨Q', s'⟩ := t'
    cases s' <;> first | exact hs.elim | skip
    have hp : Q' = Q₀.ren ρ β := hp
    subst hp
    have hv' : (Q₀.ren ρ β).recvView = some (k.ren ρ β, ρ.f x, ys.map ρ.f, Q.ren ρ β) := by rw [Proc.recvView_ren₂, hv]; rfl
    subst e
    have ek : β.f kn = d.ν.f kn := hβ kn (n₁ kn (by simp [Term.names]))
    rcases h₂.of_recv hv' with ⟨kn', c', mb', m', q', e', hc', hk', hq', rfl, rfl, rfl, rfl⟩ |
      ⟨kn', c', mb', e', hc', hk', hq', rfl, rfl, rfl, rfl⟩ | ⟨c', v', rfl⟩
    · have e' : Term.name (β.f kn) = .name kn' := e'
      cases e'
      rw [ek] at hk'
      obtain ⟨rfl, rfl⟩ := H.channel hc hk hc' hk'.base
      rw [show (mb.ren d.ν).q = mb.q.map (Msg.ren d.ν) from rfl, hq] at hq'
      cases hq'
    · have e' : Term.name (β.f kn) = .name kn' := e'
      cases e'
      rw [ek] at hk'
      obtain ⟨rfl, rfl⟩ := H.channel hc hk hc' hk'
      exact H.still ⟨ρ, β, hβ, rfl, rfl⟩
    · exact (hin' _ _ rfl).elim
  · exact (hin _ _ rfl).elim

/-- (R-ON-RECV), (R-ON-EMPTY), (R-ON-END); an input is left out. -/
theorem Twins'.on (H : Twins' P Δ Δ' S S' Pis Pis' d) {i j : Ident} {Q₁ Q₂ : Proc} {k : Term} {x : Var} {ys : List Var} {t' t₁ t₂ : Task}
    {ℓ ℓ' : Label13} {Φ₁ Φ₂ : FStore} {M₁ M₂ : Name → Option MBox} (hi : S.T i = some ⟨.on k x ys Q₁ Q₂, .run⟩) (hi' : S'.T j = some t')
    (ht : Task.Same d.ν ⟨.on k x ys Q₁ Q₂, .run⟩ t') (h₁ : LStep13 P S o ⟨.on k x ys Q₁ Q₂, .run⟩ ℓ Φ₁ M₁ t₁)
    (h₂ : LStep13 P S' o' t' ℓ' Φ₂ M₂ t₂) (hin : ∀ c v, ℓ ≠ .inp c v) (hin' : ∀ c v, ℓ' ≠ .inp c v) :
    AgreeStep P d S ℓ ℓ' Φ₁ M₁ t₁ Φ₂ M₂ t₂ := by
  have n₁ : ∀ n, n ∈ k.names → n ∈ (Proc.on k x ys Q₁ Q₂).fn := fun n hn => by simp [Proc.fn, hn]
  have n₂ : ∀ n, n ∈ Q₁.fn → n ∈ (Proc.on k x ys Q₁ Q₂).fn := fun n hn => by simp [Proc.fn, hn]
  have n₃ : ∀ n, n ∈ Q₂.fn → n ∈ (Proc.on k x ys Q₁ Q₂).fn := fun n hn => by simp [Proc.fn, hn]
  rcases h₁.of_on with ⟨kn, c, mb, m, q, e, hc, hk, hq, rfl, rfl, rfl, rfl⟩ | ⟨kn, c, mb, e, hc, hk, hq, hcl, rfl, rfl, rfl, rfl⟩ |
    ⟨kn, c, mb, e, hc, hk, hq, hcl, rfl, rfl, rfl, rfl⟩ | ⟨c, v, rfl⟩
  · obtain ⟨hmv, hmn⟩ := H.toTwins.recv_same hc hq
    obtain ⟨ρ, β, hβ, hp, hs⟩ := H.toTwins.pick hi hi' ht (m.v.names ++ m.caps) hmn
    obtain ⟨Q', s'⟩ := t'
    cases s' <;> first | exact hs.elim | skip
    have hp : Q' = .on (k.ren ρ β) (ρ.f x) (ys.map ρ.f) (Q₁.ren ρ β) (Q₂.ren ρ β) := hp
    subst hp
    subst e
    have ek : β.f kn = d.ν.f kn := hβ kn (.inl (n₁ kn (by simp [Term.names])))
    rcases h₂.of_on with ⟨kn', c', mb', m', q', e', hc', hk', hq', rfl, rfl, rfl, rfl⟩ |
      ⟨kn', c', mb', e', hc', hk', hq', _, rfl, rfl, rfl, rfl⟩ | ⟨kn', c', mb', e', hc', hk', hq', _, rfl, rfl, rfl, rfl⟩ | ⟨c', v', rfl⟩
    · have e' : Term.name (β.f kn) = .name kn' := e'
      cases e'
      rw [ek] at hk'
      obtain ⟨rfl, rfl⟩ := H.channel hc hk.base hc' hk'.base
      obtain ⟨rfl, hM⟩ := H.toTwins.taken (c := c) hq hq'
      refine ⟨rfl, d.ν, fun _ _ => rfl, H.iso.Φ, hM, ?_⟩
      rw [recvCont_ren₂ (ν := d.ν) Q₁ hmv (fun n hn => hβ n (.inr hn))]
      refine Proc.Same.task ⟨ρ, β, fun n hn => ?_, rfl⟩
      exact hβ n ((fn_recvCont hn).imp (n₂ n) id)
    all_goals first
      | exact (hin' _ _ rfl).elim
      | (have e' : Term.name (β.f kn) = .name kn' := e'
         cases e'
         rw [ek] at hk'
         obtain ⟨rfl, rfl⟩ := H.channel hc hk.base hc' hk'
         rw [show (mb.ren d.ν).q = mb.q.map (Msg.ren d.ν) from rfl, hq] at hq'
         cases hq')
  all_goals try exact (hin _ _ rfl).elim
  all_goals
    obtain ⟨ρ, β, hβ, hp, hs⟩ := ht
    obtain ⟨Q', s'⟩ := t'
    cases s' <;> first | exact hs.elim | skip
    have hp : Q' = .on (k.ren ρ β) (ρ.f x) (ys.map ρ.f) (Q₁.ren ρ β) (Q₂.ren ρ β) := hp
    subst hp
    subst e
    have ek : β.f kn = d.ν.f kn := hβ kn (n₁ kn (by simp [Term.names]))
    rcases h₂.of_on with ⟨kn', c', mb', m', q', e', hc', hk', hq', rfl, rfl, rfl, rfl⟩ |
      ⟨kn', c', mb', e', hc', hk', hq', hcl', rfl, rfl, rfl, rfl⟩ | ⟨kn', c', mb', e', hc', hk', hq', hcl', rfl, rfl, rfl, rfl⟩ |
      ⟨c', v', rfl⟩
  all_goals try exact (hin' _ _ rfl).elim
  all_goals
    have e' : Term.name (β.f kn) = .name kn' := e'
    cases e'
    rw [ek] at hk'
  · obtain ⟨rfl, rfl⟩ := H.channel hc hk hc' hk'.base
    rw [show (mb.ren d.ν).q = mb.q.map (Msg.ren d.ν) from rfl, hq] at hq'
    cases hq'
  · obtain ⟨rfl, rfl⟩ := H.channel hc hk hc' hk'
    exact H.still ⟨ρ, β, hβ, rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := H.channel hc hk hc' hk'
    exact (hcl (H.iso.closed_iff.mp hcl')).elim
  · obtain ⟨rfl, rfl⟩ := H.channel hc hk hc' hk'.base
    rw [show (mb.ren d.ν).q = mb.q.map (Msg.ren d.ν) from rfl, hq] at hq'
    cases hq'
  · obtain ⟨rfl, rfl⟩ := H.channel hc hk hc' hk'
    exact (hcl' (H.iso.closed hcl)).elim
  · exact H.still (Proc.Same.rest hβ n₃).task

/-! ### Futures -/

/-- (R-BIND). -/
theorem Twins.bind (H : Twins P Δ Δ' S S' Pis Pis' d) {φ : Name} {v : Term} {Q : Proc} {t' t₂ : Task} {ℓ' : Label13}
    {Φ₂ : FStore} {M₂ : Name → Option MBox} (ht : Task.Same d.ν ⟨.act (.bind (.fut φ) v) Q, .run⟩ t') (hv : v.vars = [])
    (h₂ : LStep13 P S' o' t' ℓ' Φ₂ M₂ t₂) :
    AgreeStep P d S .tau ℓ' (setAt S.Φ φ (some (.val v))) S.M ⟨Q, .run⟩ Φ₂ M₂ t₂ := by
  obtain ⟨ρ, β, hβ, hp, hs⟩ := ht
  obtain ⟨Q', s'⟩ := t'
  cases s' <;> first | exact hs.elim | skip
  have hp : Q' = .act (.bind (.fut (β.f φ)) (v.ren ρ β)) (Q.ren ρ β) := hp
  subst hp
  cases h₂ <;> no_view
  have e : β.f φ = d.ν.f φ := hβ φ (by simp [Proc.fn, Action.names, Cap.names])
  have ev : v.ren Ren.id d.ν = v.ren ρ β := Term.ren_value hv (fun n hn => hβ n (by simp [Proc.fn, Action.names, hn]))
  refine ⟨rfl, d.ν, fun _ _ => rfl, ?_, H.iso.M, (Proc.Same.rest hβ (fun n hn => by simp [Proc.fn, hn])).task⟩
  rw [e, ← ev]
  exact setAt_mates (r := FutVal.ren d.ν) H.iso.Φ φ (some (.val v))

/-- (R-WAIT-READY), (R-WAIT-SUSP). -/
theorem Twins.wait (H : Twins P Δ Δ' S S' Pis Pis' d) {i j : Ident} {k : Term} {x : Var} {Q : Proc} {t' t₁ t₂ : Task} {ℓ ℓ' : Label13}
    {Φ₁ Φ₂ : FStore} {M₁ M₂ : Name → Option MBox} (hi : S.T i = some ⟨.act (.wait k x) Q, .run⟩) (hi' : S'.T j = some t')
    (ht : Task.Same d.ν ⟨.act (.wait k x) Q, .run⟩ t') (h₁ : LStep13 P S o ⟨.act (.wait k x) Q, .run⟩ ℓ Φ₁ M₁ t₁)
    (h₂ : LStep13 P S' o' t' ℓ' Φ₂ M₂ t₂) : AgreeStep P d S ℓ ℓ' Φ₁ M₁ t₁ Φ₂ M₂ t₂ := by
  cases h₁ <;> no_view
  · rename_i φ v hφ
    have ha : ∀ n, n ∈ v.names → Alloc13 P S n := (H.left.tidy H.ok).val φ v hφ
    obtain ⟨_, _, hty⟩ := H.left.store φ _ hφ
    have hv : v.vars = [] := (hty v rfl).value
    obtain ⟨ρ, β, hβ, hp, hs⟩ := H.pick hi hi' ht v.names ha
    obtain ⟨Q', s'⟩ := t'
    cases s' <;> first | exact hs.elim | skip
    have hp : Q' = .act (.wait (.name (β.f φ)) (ρ.f x)) (Q.ren ρ β) := hp
    subst hp
    have e : β.f φ = d.ν.f φ := hβ φ (.inl (by simp [Proc.fn, Action.names, Term.names]))
    have hφ' := H.iso.Φ_some hφ
    cases h₂ <;> no_view
    · rename_i v' hv'
      rw [e, hφ'] at hv'
      cases hv'
      rw [Proc.subst_value (ν := d.ν) Q hv (fun n hn => hβ n (.inr hn))]
      refine H.still (Proc.Same.task ⟨ρ, β, fun n hn => hβ n ((fn_subst_single hn).imp (fun hn => ?_) id), rfl⟩)
      simp [Proc.fn, hn]
    · rename_i hv'
      rw [e, hφ'] at hv'
      cases hv'
  · rename_i φ hφ
    obtain ⟨ρ, β, hβ, hp, hs⟩ := ht
    obtain ⟨Q', s'⟩ := t'
    cases s' <;> first | exact hs.elim | skip
    have hp : Q' = .act (.wait (.name (β.f φ)) (ρ.f x)) (Q.ren ρ β) := hp
    subst hp
    have e : β.f φ = d.ν.f φ := hβ φ (by simp [Proc.fn, Action.names, Term.names])
    have hφ' := H.iso.Φ_some hφ
    cases h₂ <;> no_view
    · rename_i v' hv'
      rw [e, hφ'] at hv'
      cases hv'
    · exact H.still ⟨ρ, β, hβ, rfl, e⟩

/-- (R-WAKE) of a task that is not doomed. -/
theorem Twins.wake (H : Twins P Δ Δ' S S' Pis Pis' d) {Q : Proc} {s : Status} {t' t₁ t₂ : Task} {ℓ ℓ' : Label13} {Φ₁ Φ₂ : FStore}
    {M₁ M₂ : Name → Option MBox} (hs : (∃ φ, s = .waitf φ) ∨ (∃ c, s = .waitc c) ∨ ∃ c, s = .blk c) (ht : Task.Same d.ν ⟨Q, s⟩ t')
    (h₁ : LStep13 P S o ⟨Q, s⟩ ℓ Φ₁ M₁ t₁) (h₂ : LStep13 P S' o' t' ℓ' Φ₂ M₂ t₂) : AgreeStep P d S ℓ ℓ' Φ₁ M₁ t₁ Φ₂ M₂ t₂ := by
  obtain ⟨ρ, β, hβ, hp, hst⟩ := ht
  obtain ⟨Q', s'⟩ := t'
  rcases hs with ⟨φ, rfl⟩ | ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> cases s' <;> first | exact hst.elim | skip
  all_goals
    cases h₁
    cases h₂
    exact H.still ⟨ρ, β, hβ, hp, trivial⟩

/-! ### A call -/

theorem paramProm_pvar : ∀ {sig : List ParamTy} {ys : List Var} {y : Var}, paramProm sig ys (.pvar y) ≠ none → y ∈ ys
  | [], _, _, h => (h rfl).elim
  | .val _ _ :: _, [], _, h => (h rfl).elim
  | .prom _ :: _, [], _, h => (h rfl).elim
  | .val _ _ :: sig, _ :: ys, y, h => List.mem_cons_of_mem _ (paramProm_pvar (sig := sig) (ys := ys) h)
  | .prom τ :: sig, z :: ys, y, h => by
    by_cases e : y = z
    · subst e; exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ (paramProm_pvar (sig := sig) (ys := ys) (fun hn => h ?_))
      show (paramProm sig ys).ins (.pvar z) τ (.pvar y) = none
      rw [PCtx.ins_other _ (fun e' => e (Cap.pvar.inj e'))]; exact hn

/-- What is known of a variant: its free names are of `Ext`, its binders are not, its promise variables are bound or parameters. -/
theorem variant_facts (hP : P.Ok) {q : Ref} {ys : List Var} {B : Proc} (h : P.procVariant q ys B) :
    (∀ n, n ∈ B.fn → P.D.ext n ≠ none) ∧ (∀ n, n ∈ B.bn → P.D.ext n = none) ∧ ∀ y, y ∈ B.pvs → y ∈ ys ++ B.vars := by
  obtain ⟨sig, _, hok⟩ := hP.procOk q ys B h
  refine ⟨fun n hn => hok.typed.fn_dom (fun φ hφ => (hφ (paramProm_fut _ _ _)).elim) n hn, hok.typed.bn_fresh, fun y hy => ?_⟩
  rcases hok.typed.pvs_bound y hy with h' | h'
  · exact List.mem_append_left _ (paramProm_pvar h')
  · exact List.mem_append_right _ (Proc.mem_vars_of_mem_bv h')

/-- Two variants of one clause are renamings of each other, and the renaming keeps the channels of `Ext`. -/
theorem variants_same (hpv : ∀ q ys B, P.procVariant q ys B ↔ procVariants P.D q ys B) {q : Ref} {ys ys' : List Var} {B B' : Proc}
    (h : P.procVariant q ys B) (h' : P.procVariant q ys' B') :
    ∃ r n : Ren, ys' = ys.map r.f ∧ B' = B.ren r n ∧ ∀ c, P.D.ext c ≠ none → n.f c = c := by
  obtain ⟨_, _, ys₀, B₀, hc, ρ₁, ν₁, h₁, rfl, rfl⟩ := (hpv q ys B).mp h
  obtain ⟨_, _, ys₀', B₀', hc', ρ₂, ν₂, h₂, rfl, rfl⟩ := (hpv q ys' B').mp h'
  rw [hc] at hc'
  cases hc'
  refine ⟨ρ₁.inv.comp ρ₂, ν₁.inv.comp ν₂, ?_, ?_, fun c hc => ?_⟩
  · rw [List.map_map]
    exact List.map_congr_left (fun x _ => by show ρ₂.f x = ρ₂.f (ρ₁.g (ρ₁.f x)); rw [ρ₁.gf])
  · rw [← Proc.tsubst_ren₂, Proc.ren_ren]
    congr 1
    have e : ∀ a b : Ren, a.comp (a.inv.comp b) = b := fun a b => Ren.ext'
      (funext fun x => by show b.f (a.g (a.f x)) = b.f x; rw [a.gf]) (funext fun x => by show a.g (a.f (b.g x)) = b.g x; rw [a.gf])
    rw [e, e]
  · show ν₂.f (ν₁.g c) = c
    rw [show ν₁.g c = c from ν₁.g_eq_iff.mpr (h₁ c hc).symm, h₂ c hc]

/-- (R-PROC). -/
theorem Twins.proc (H : Twins P Δ Δ' S S' Pis Pis' d) (hpv : ∀ q ys B, P.procVariant q ys B ↔ procVariants P.D q ys B) {i j : Ident}
    {q : Ref} {es : List Actual} {Q : Proc} {ys : List Var} {B : Proc} {t' t₂ : Task} {ℓ' : Label13} {Φ₂ : FStore}
    {M₂ : Name → Option MBox} (hi : S.T i = some ⟨.act (.call q es) Q, .run⟩) (hi' : S'.T j = some t')
    (ht : Task.Same d.ν ⟨.act (.call q es) Q, .run⟩ t') (hv : P.procVariant q ys B)
    (hf : ∀ z, z ∈ ys ++ B.vars → z ∉ (Proc.act (.call q es) Q).vars) (hbn : ∀ c, c ∈ B.bn → Unalloc13 P S c ∧ c ∉ Q.bn)
    (h₂ : LStep13 P S' o' t' ℓ' Φ₂ M₂ t₂) : AgreeStep P d S .tau ℓ' S.Φ S.M ⟨expand ys B es Q, .run⟩ Φ₂ M₂ t₂ := by
  have hbv := fun {y} => H.left.pvs_bv hi (y := y)
  have hfa := fun {n} => H.alloc_fn hi (n := n)
  have hbu := fun {b} => H.left.bn_unalloc hi (b := b)
  have hbu' := fun {b} => H.right.bn_unalloc hi' (b := b)
  obtain ⟨ρ, β, hβ, hp, hs⟩ := ht
  obtain ⟨Q', s'⟩ := t'
  cases s' <;> first | exact hs.elim | skip
  have hp : Q' = .act (.call q (es.map (Actual.ren ρ β))) (Q.ren ρ β) := hp
  subst hp
  cases h₂ <;> no_view
  rename_i ys' B' hv' hbn' hf'
  obtain ⟨r, n, rfl, rfl, hn⟩ := variants_same hpv hv hv'
  obtain ⟨f₁, f₂, f₃⟩ := variant_facts H.ok hv
  -- the variables: `r` on those of the clause, `ρ` on those of the task
  let W : Proc := .act (.call q es) Q
  let V := ys ++ B.vars
  let f : Nat → Nat := fun x => if x ∈ V then r.f x else ρ.f x
  have fV : ∀ x, x ∈ V → f x = r.f x := fun x hx => ite_eq_left hx
  have fW : ∀ x, x ∈ W.vars → f x = ρ.f x := fun x hx => ite_eq_right (fun hn => hf x hn hx)
  have mixed : ∀ a b, a ∈ V → b ∈ W.vars → r.f a ≠ ρ.f b := by
    intro a b ha hb e
    refine hf' (r.f a) ?_ ?_
    · rw [Proc.vars_ren, ← List.map_append]; exact List.mem_map_of_mem ha
    · have : ρ.f b ∈ (W.ren ρ β).vars := by rw [Proc.vars_ren]; exact List.mem_map_of_mem hb
      rw [e]; exact this
  obtain ⟨R, hR, _⟩ := Ren.extend f ((V ++ W.vars) ++ (V ++ W.vars).map f) (V ++ W.vars) (fun a ha b hb e => by
    rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hb with hb | hb
    · rw [fV a ha, fV b hb] at e; exact r.f_inj e
    · rw [fV a ha, fW b hb] at e; exact (mixed a b ha hb e).elim
    · rw [fW a ha, fV b hb] at e; exact (mixed b a hb ha e.symm).elim
    · rw [fW a ha, fW b hb] at e; exact ρ.f_inj e)
    (fun a ha => ⟨List.mem_append_left _ ha, List.mem_append_right _ (List.mem_map_of_mem ha)⟩)
  have RV : ∀ x, x ∈ V → R.f x = r.f x := fun x hx => (hR x (List.mem_append_left _ hx)).trans (fV x hx)
  have RW : ∀ x, x ∈ W.vars → R.f x = ρ.f x := fun x hx => (hR x (List.mem_append_right _ hx)).trans (fW x hx)
  -- the names: `n` on the binders of the clause, `β` on those of the task, `ν` on all others
  let g : Nat → Nat := fun c => if c ∈ B.bn then n.f c else if c ∈ Q.bn then β.f c else d.ν.f c
  have g₁ : ∀ c, c ∈ B.bn → g c = n.f c := fun c hc => ite_eq_left hc
  have g₂ : ∀ c, c ∈ Q.bn → g c = β.f c := fun c hc => (ite_eq_right (fun hb => (hbn c hb).2 hc)).trans (ite_eq_left hc)
  have g₃ : ∀ c, Alloc13 P S c → g c = d.ν.f c := fun c hc =>
    (ite_eq_right (fun hb => unalloc_iff.mp (hbn c hb).1 hc)).trans (ite_eq_right (fun hb => hbu (b := c) hb hc))
  have al : ∀ c, c ∈ B.fn ++ W.fn → Alloc13 P S c := fun c hc => by
    rcases List.mem_append.mp hc with hc | hc
    · exact .inr (.inr (.inr (f₁ c hc)))
    · exact hfa hc
  have un₁ : ∀ c, c ∈ B.bn → ¬ Alloc13 P S' (n.f c) ∧ n.f c ∉ (Q.ren ρ β).bn := fun c hc => by
    obtain ⟨h₁, h₂⟩ := hbn' (n.f c) (by rw [Proc.bn_ren]; exact List.mem_map_of_mem hc)
    exact ⟨unalloc_iff.mp h₁, h₂⟩
  have un₂ : ∀ c, c ∈ Q.bn → ¬ Alloc13 P S' (β.f c) := fun c hc => hbu' (b := β.f c) (by
    show β.f c ∈ (Q.ren ρ β).bn; rw [Proc.bn_ren]; exact List.mem_map_of_mem hc)
  have a' : ∀ c, Alloc13 P S c → Alloc13 P S' (d.ν.f c) := fun c hc => H.iso.alloc hc
  let A := B.bn ++ (Q.bn ++ (B.fn ++ W.fn))
  obtain ⟨N, hN, _⟩ := Ren.extend g (A ++ A.map g) A (fun a ha b hb e => by
    rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hb with hb | hb
    · rw [g₁ a ha, g₁ b hb] at e; exact n.f_inj e
    · exfalso
      rcases List.mem_append.mp hb with hb | hb
      · rw [g₁ a ha, g₂ b hb] at e
        exact (un₁ a ha).2 (by rw [e, Proc.bn_ren]; exact List.mem_map_of_mem hb)
      · rw [g₁ a ha, g₃ b (al b hb)] at e; exact (un₁ a ha).1 (e ▸ a' b (al b hb))
    · exfalso
      rcases List.mem_append.mp ha with ha | ha
      · rw [g₂ a ha, g₁ b hb] at e
        exact (un₁ b hb).2 (by rw [← e, Proc.bn_ren]; exact List.mem_map_of_mem ha)
      · rw [g₃ a (al a ha), g₁ b hb] at e; exact (un₁ b hb).1 (e ▸ a' a (al a ha))
    · rcases List.mem_append.mp ha with ha | ha <;> rcases List.mem_append.mp hb with hb | hb
      · rw [g₂ a ha, g₂ b hb] at e; exact β.f_inj e
      · rw [g₂ a ha, g₃ b (al b hb)] at e; exact (un₂ a ha (e ▸ a' b (al b hb))).elim
      · rw [g₃ a (al a ha), g₂ b hb] at e; exact (un₂ b hb (e ▸ a' a (al a ha))).elim
      · rw [g₃ a (al a ha), g₃ b (al b hb)] at e; exact d.ν.f_inj e)
    (fun a ha => ⟨List.mem_append_left _ ha, List.mem_append_right _ (List.mem_map_of_mem ha)⟩)
  have NB : ∀ c, c ∈ B.fn ∨ c ∈ B.bn → n.f c = N.f c := fun c hc => by
    rcases hc with hc | hc
    · rw [hN c (by simp [A, hc]), g₃ c (al c (List.mem_append_left _ hc)), hn c (f₁ c hc), H.iso.ext c (f₁ c hc)]
    · rw [hN c (by simp [A, hc]), g₁ c hc]
  have NW : ∀ c, c ∈ W.fn → N.f c = d.ν.f c := fun c hc => by rw [hN c (by simp [A, hc]), g₃ c (hfa hc)]
  have NQ : ∀ c, c ∈ W.fn ∨ c ∈ Q.bn → β.f c = N.f c := fun c hc => by
    rcases hc with hc | hc
    · rw [NW c hc, hβ c hc]
    · rw [hN c (by simp [A, hc]), g₂ c hc]
  -- so both sides are renamed by the two
  have eys : ys.map r.f = ys.map R.f := List.map_congr_left (fun y hy => (RV y (List.mem_append_left _ hy)).symm)
  have eB : B.ren r n = B.ren R N :=
    (Proc.ren_vars_congr B (fun x hx => (RV x (hx.elim (List.mem_append_right _) (f₃ x))).symm)).trans (Proc.ren_names_congr B NB)
  have hpvW : ∀ y, y ∈ W.pvs → y ∈ W.vars := fun y hy => Proc.mem_vars_of_mem_bv (hbv hy)
  have eQ : Q.ren ρ β = Q.ren R N :=
    (Proc.ren_vars_congr Q (fun x hx => (RW x (hx.elim (List.mem_append_right _) (fun hx => hpvW x (List.mem_append_right _ hx)))).symm)).trans
      (Proc.ren_names_congr Q (fun c hc => NQ c (hc.imp (List.mem_append_right _) id)))
  have ees : es.map (Actual.ren ρ β) = es.map (Actual.ren R N) :=
    (Actual.map_ren_vars_congr (fun x hx => (RW x (hx.elim (List.mem_append_left _) (fun hx => hpvW x (List.mem_append_left _ hx)))).symm)).trans
      (Actual.map_ren_names_congr es (fun c hc => NQ c (.inl (List.mem_append_left _ hc))))
  refine H.still (Proc.Same.task ⟨R, N, fun c hc => ?_, by rw [eys, eB, eQ, ees, expand_ren₂]⟩)
  rcases fn_expand hc with hc | hc | hc
  · rw [← NB c (.inl hc), hn c (f₁ c hc), H.iso.ext c (f₁ c hc)]
  · exact NW c (List.mem_append_right _ hc)
  · exact NW c (List.mem_append_left _ hc)

/-! ### Unifiers -/

theorem IsMgu.app_names {θ : Subst} {ts us : List Term} (h : IsMgu θ ts us) {n : Name} (hn : θ.Rng n) :
    n ∈ Term.namesL ts ∨ n ∈ Term.namesL us := h.rng_names hn

/-- What a task does after a unifier, in both states. -/
theorem Proc.Same.after {ρ β ν : Ren} {ts us ts' us' : List Term} {θ θ' : Subst} {Q : Proc} (hθ : IsMgu θ ts us)
    (hθ' : IsMgu θ' ts' us') (e₁ : ts' = ts.map (Term.ren ρ β)) (e₂ : us' = us.map (Term.ren ρ β))
    (hb : ∀ x, x ∈ Q.bv ∨ x ∈ Q.pvs → x ∉ Term.varsL ts ∧ x ∉ Term.varsL us) (hQ : ∀ n, n ∈ Q.fn → β.f n = ν.f n)
    (h₁ : ∀ n, n ∈ Term.namesL ts → β.f n = ν.f n) (h₂ : ∀ n, n ∈ Term.namesL us → β.f n = ν.f n) :
    (Q.subst θ).Same ν ((Q.ren ρ β).subst θ') := by
  subst e₁; subst e₂
  obtain ⟨ρ', e, _⟩ := hθ.proc_ren₂ hθ' hb
  refine ⟨ρ', β, fun n hn => ?_, e⟩
  rcases Proc.fn_subst _ _ hn with h | h
  · exact hQ n h
  · exact (hθ.rng_names h).elim (h₁ n) (h₂ n)

/-- The variables that the action of a task has are no binders of what is left. -/
theorem Twins.apart (H : Twins P Δ Δ' S S' Pis Pis' d) {i : Ident} {t : Task} (hi : S.T i = some t) :
    ∃ Γ : Ctx, Typed P.D VSet.empty Γ Δ (Pis i) t.proc ∧ Γ.AllU ∧ ∀ x, x ∈ t.proc.bv ∨ x ∈ t.proc.pvs → Γ x = none := by
  obtain ⟨Γ, hU, hty⟩ := (H.left.tasks i t hi).proc
  exact ⟨Γ, hty, hU, fun x hx => hty.bv_fresh x (hx.elim id (H.left.pvs_bv hi))⟩

/-- (R-EXISTS). -/
theorem Twins.ex (H : Twins P Δ Δ' S S' Pis Pis' d) {i : Ident} {x x' : Var} {τ : Ty} {Q : Proc} {t' t₂ : Task} {ℓ' : Label13}
    {Φ₂ : FStore} {M₂ : Name → Option MBox} (hi : S.T i = some ⟨.ex x τ Q, .run⟩) (ht : Task.Same d.ν ⟨.ex x τ Q, .run⟩ t')
    (h₁ : x' ≠ x) (h₃ : x' ∉ Q.vars) (h₂ : LStep13 P S' o' t' ℓ' Φ₂ M₂ t₂) :
    AgreeStep P d S .tau ℓ' S.Φ S.M ⟨Q.subst (Subst.single x (.var x')), .run⟩ Φ₂ M₂ t₂ := by
  have hpv : ∀ y, y ∈ Q.pvs → y ∈ x :: Q.bv := fun y hy => H.left.pvs_bv hi (y := y) hy
  obtain ⟨ρ, β, hβ, hp, hs⟩ := ht
  obtain ⟨Q', s'⟩ := t'
  cases s' <;> first | exact hs.elim | skip
  have hp : Q' = .ex (ρ.f x) τ (Q.ren ρ β) := hp
  subst hp
  cases h₂ <;> no_view
  rename_i x'' h₁' h₃'
  obtain ⟨ρ', a, b⟩ := Ren.set_one ρ x' x''
  have old : ∀ y, y ∈ x :: Q.vars → ρ'.f y = ρ.f y := fun y hy => by
    refine b y (fun e => ?_) (fun e => ?_)
    · rcases List.mem_cons.mp hy with hy | hy
      · exact h₁ (e ▸ hy)
      · exact h₃ (e ▸ hy)
    · rcases List.mem_cons.mp hy with hy | hy
      · exact h₁' (by rw [← e, hy])
      · exact h₃' (by rw [← e, Proc.vars_ren]; exact List.mem_map_of_mem hy)
  have key : (Q.ren ρ β).subst (Subst.single (ρ.f x) (.var x'')) = (Q.subst (Subst.single x (.var x'))).ren ρ' β := by
    refine Proc.subst_ren₂ Q (fun y hy => old y (List.mem_cons_of_mem _ (Proc.mem_vars_of_mem_bv hy)))
      (fun y hy => old y ((List.mem_cons.mp (hpv y hy)).elim (fun e => e ▸ List.mem_cons_self)
        (fun h => List.mem_cons_of_mem _ (Proc.mem_vars_of_mem_bv h)))) (fun y hy => ?_)
    by_cases e : y = x
    · subst e; simp [Subst.app, Subst.single, Term.ren, a]
    · have e' : ¬ ρ.f y = ρ.f x := fun h => e (ρ.f_inj h)
      simp [Subst.app, Subst.single, e, e', Term.ren, old y (List.mem_cons_of_mem _ hy)]
  refine H.still (Proc.Same.task ⟨ρ', β, fun n hn => ?_, key⟩)
  exact hβ n ((fn_subst_single hn).elim id (fun h => by cases h))

/-- (R-UNIFY). -/
theorem Twins.unify (H : Twins P Δ Δ' S S' Pis Pis' d) {i : Ident} {t₁ u₁ : Term} {Q : Proc} {θ : Subst} {t' t₂ : Task}
    {ℓ' : Label13} {Φ₂ : FStore} {M₂ : Name → Option MBox} (hi : S.T i = some ⟨.act (.unify t₁ u₁) Q, .run⟩)
    (ht : Task.Same d.ν ⟨.act (.unify t₁ u₁) Q, .run⟩ t') (hθ : IsMgu θ [t₁] [u₁]) (h₂ : LStep13 P S' o' t' ℓ' Φ₂ M₂ t₂) :
    AgreeStep P d S .tau ℓ' S.Φ S.M ⟨Q.subst θ, .run⟩ Φ₂ M₂ t₂ := by
  obtain ⟨Γ, hty, _, hfr⟩ := H.apart hi
  have hty : Typed P.D VSet.empty Γ Δ (Pis i) (.act (.unify t₁ u₁) Q) := hty
  obtain ⟨ρ, β, hβ, hp, hs⟩ := ht
  obtain ⟨Q', s'⟩ := t'
  cases s' <;> first | exact hs.elim | skip
  have hp : Q' = .act (.unify (t₁.ren ρ β) (u₁.ren ρ β)) (Q.ren ρ β) := hp
  subst hp
  cases h₂ <;> no_view
  rename_i θ' hθ'
  cases hty with
  | unify a b _ =>
    refine H.still (Proc.Same.after (ρ := ρ) (β := β) hθ hθ' rfl rfl (fun x hx => ?_) (fun n hn => hβ n (by simp [Proc.fn, hn]))
      (fun n hn => hβ n ?_) (fun n hn => hβ n ?_)).task
    · have hx' : Γ x = none := hfr x (hx.imp (fun hx => by simp [Proc.bv, hx]) (fun hx => List.mem_append_right _ hx))
      refine ⟨fun hn => ?_, fun hn => ?_⟩
      · simp only [Term.varsL, List.append_nil] at hn; exact a.vars_dom x hn hx'
      · simp only [Term.varsL, List.append_nil] at hn; exact b.vars_dom x hn hx'
    · simp only [Term.namesL, List.append_nil] at hn; simp [Proc.fn, Action.names, hn]
    · simp only [Term.namesL, List.append_nil] at hn; simp [Proc.fn, Action.names, hn]

/-! ### Searches -/

/-- If the task searches, a negated call or an aggregate that comes next gets no names but those of `Ext` (`Goal.Tame`). -/
def Task.Tame (D : Decls) (t : Task) : Prop := ∀ Ξ A, t.st = .srch Ξ A → Ξ.Tame D

theorem Branch.rename_eq {π ν : Ren} (b : Branch) : b.rename π ν = (b.rename Ren.id ν).ren π := by
  have hs : Term.ren π ν = Term.ren π Ren.id ∘ Term.ren Ren.id ν := funext fun t => (Term.ren_ren Ren.id ν π Ren.id t).symm
  refine Prod.ext ?_ (Goal.ren_ren Ren.id ν π Ren.id b.2).symm
  show b.1.map _ = (b.1.map _).map _
  rw [List.map_map, hs]

/-- Stacks that are the same up to names: the one with the names of the other is a variant of it. -/
theorem Stack.Same.variant {ν : Ren} : ∀ {Ξ Ξ' : Stack}, Stack.Same ν Ξ Ξ' → Stack.Variant (Ξ.map (Branch.rename Ren.id ν)) Ξ'
  | [], [], _ => trivial
  | [], _ :: _, h | _ :: _, [], h => h.elim
  | b :: _, _ :: _, ⟨⟨π, e⟩, h⟩ => ⟨⟨π, e.trans (Branch.rename_eq b)⟩, Stack.Same.variant h⟩

theorem Stack.Variant.same {ν : Ren} : ∀ {Ξ Ξ' : Stack}, Stack.Variant (Ξ.map (Branch.rename Ren.id ν)) Ξ' → Stack.Same ν Ξ Ξ'
  | [], [], _ => trivial
  | [], _ :: _, h | _ :: _, [], h => h.elim
  | b :: _, _ :: _, ⟨⟨π, e⟩, h⟩ => ⟨⟨π, e.trans (Branch.rename_eq b).symm⟩, Stack.Variant.same h⟩

theorem SStep.not_nil {Ξ' : Stack} (h : SStep P [] Ξ') : False := by cases h

theorem SStep.not_answer {r : List Term} {R Ξ' : Stack} (h : SStep P ((r, .nil) :: R) Ξ') : False := by cases h

/-- What a task can do that searches. -/
theorem LStep13.of_srch {S : State13} {W : Proc} {Ξ : Stack} {A : List Term} {ℓ : Label13} {Φ : FStore} {M : Name → Option MBox}
    {t₂ : Task} (h : LStep13 P S o ⟨W, .srch Ξ A⟩ ℓ Φ M t₂) : ℓ = .tau ∧ Φ = S.Φ ∧ M = S.M ∧
    ((∃ Ξ₁, SStep P Ξ Ξ₁ ∧ t₂ = ⟨W, .srch Ξ₁ A⟩) ∨
     (∃ p ū Q r R θ, W = .act (.once p ū) Q ∧ Ξ = (r, .nil) :: R ∧ IsMgu θ ū r ∧ t₂ = ⟨Q.subst θ, .run⟩) ∨
     (∃ p ū Q₁ Q₂ r R θ, W = .ite p ū Q₁ Q₂ ∧ Ξ = (r, .nil) :: R ∧ IsMgu θ ū r ∧ t₂ = ⟨Q₁.subst θ, .run⟩) ∨
     (∃ p ū Q₁ Q₂, W = .ite p ū Q₁ Q₂ ∧ Ξ = [] ∧ t₂ = ⟨Q₂, .run⟩) ∨
     (∃ u t p ū Q r R η, W = .act (.all .dfs u t p ū) Q ∧ Ξ = (r, .nil) :: R ∧ IsMgu η ū r ∧ t₂ = ⟨W, .srch R (A ++ [t.subst η])⟩) ∨
     (∃ u t p ū Q s θ, W = .act (.all .dfs u t p ū) Q ∧ Ξ = [] ∧ SetOf P (fun v => v ∈ A) s ∧ IsMgu θ [u] [s] ∧
        t₂ = ⟨Q.subst θ, .run⟩)) := by
  cases h with
  | search _ hs => exact ⟨rfl, rfl, rfl, .inl ⟨_, hs, rfl⟩⟩
  | onceYes hθ => exact ⟨rfl, rfl, rfl, .inr (.inl ⟨_, _, _, _, _, _, rfl, rfl, hθ, rfl⟩)⟩
  | ifYes hθ => exact ⟨rfl, rfl, rfl, .inr (.inr (.inl ⟨_, _, _, _, _, _, _, rfl, rfl, hθ, rfl⟩))⟩
  | ifNo => exact ⟨rfl, rfl, rfl, .inr (.inr (.inr (.inl ⟨_, _, _, _, rfl, rfl, rfl⟩)))⟩
  | allAns hη => exact ⟨rfl, rfl, rfl, .inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, _, _, _, rfl, rfl, hη, rfl⟩))))⟩
  | allDone hs hθ => exact ⟨rfl, rfl, rfl, .inr (.inr (.inr (.inr (.inr ⟨_, _, _, _, _, _, _, rfl, rfl, hs, hθ, rfl⟩))))⟩

/-- What is known of a search in a well-typed state. -/
structure SearchFacts (P : Program) (Δ : NCtx) (W : Proc) (Ξ : Stack) (A : List Term) : Prop where
  /-- its names are those of the process, or of `Ext` -/
  names : ∀ b, b ∈ Ξ → ∀ n, n ∈ Term.namesL b.1 ∨ n ∈ b.2.names → n ∈ W.fn ∨ P.D.ext n ≠ none
  /-- its branches are well-moded -/
  moded : ∃ τs : List Ty, ∀ b, b ∈ Ξ → WM P.D Δ b.1 τs b.2
  /-- an answer is ground -/
  ground : ∀ r R, Ξ = (r, .nil) :: R → Term.varsL r = []
  /-- the binders of an equation at the head are apart -/
  apart : ∀ b, Ξ.head? = some b → b.UnifyApart
  /-- what an `all` collects are values of one name-free type, in the order of §1.2 -/
  value : ∀ u t p ū Q, W = .act (.all .dfs u t p ū) Q → ∃ τ : Ty, τ.NameFree P.D ∧
    (∀ v, v ∈ A → HasTy P.D NCtx.empty Ctx.empty v τ) ∧
    ∀ r R η, Ξ = (r, .nil) :: R → IsMgu η ū r → HasTy P.D NCtx.empty Ctx.empty (t.subst η) τ

theorem HasTy.free_value {D : Decls} {Δ : NCtx} {v : Term} {τ : Ty} (h : HasTy D Δ Ctx.empty v τ) (hτ : τ.NameFree D) :
    HasTy D NCtx.empty Ctx.empty v τ := h.to_empty_world (fun x hx => by rw [h.value] at hx; cases hx) hτ

theorem WTW13U.searchFacts {Pis : Ident → PCtx} (hP : P.Ok) (h : WTW13U P Δ S Pis) {i : Ident} {W : Proc} {Ξ : Stack} {A : List Term}
    (hi : S.T i = some ⟨W, .srch Ξ A⟩) : SearchFacts P Δ W Ξ A := by
  have ht := h.tasks i _ hi
  obtain ⟨Γ, hU, hty⟩ := ht.proc
  have hty : Typed P.D VSet.empty Γ Δ (Pis i) W := hty
  obtain ⟨p, ū, ot, Y, hf, htrav, hA⟩ := ht.inv Ξ A rfl
  have hf : QForm W p ū ot := hf
  have hr := hf.realized hU hty
  have lift : ∀ n, QNames P ū n → n ∈ W.fn ∨ P.D.ext n ≠ none := fun n hn => hn.imp (hf.names.1 n) id
  obtain ⟨sig, hsig, hwm, hY⟩ := lemma5_trav' hP hr htrav
  refine ⟨fun b hb n hn => ?_, ⟨_, fun b hb => (hwm b hb).1⟩, fun r R e => ?_, fun b hb => ?_, fun u t p' ū' Q e => ?_⟩
  · obtain ⟨hb', _⟩ := trav_names hP hr htrav
    exact lift n (hn.elim ((hb' b hb).1 n) ((hb' b hb).2 n))
  · exact List.eq_nil_iff_forall_not_mem.mpr (lemma5_d_answer (hwm (r, .nil) (by rw [e]; exact List.mem_cons_self))).1
  · exact (hwm b (by cases Ξ with
      | nil => cases hb
      | cons c R => cases hb; exact List.mem_cons_self)).unifyApart
  · subst e
    cases hf with
    | all =>
      have hA : ∀ v, v ∈ A ↔ ∃ η, η ∈ Y ∧ v = t.subst η := hA
      cases hty with
      | @all _ Γ₁ _ _ _ _ _ τ _ _ _ hq' ht' hg hd hnf _ _ =>
        obtain ⟨sig', hs', ha, e⟩ := hq'
        rw [e] at ht' hg
        have hinv := Trav.inv hP (mguTyped P.D) (lemma5_a_sig hU hs' ha) htrav
        refine ⟨τ, hnf, fun v hv => ?_, fun r R η e' hη => ?_⟩
        · obtain ⟨η, hη, rfl⟩ := (hA v).mp hv
          obtain ⟨r, hmg, hrc, hrt⟩ := hinv.2 η hη
          exact (template_value (mguTyped P.D) hU ha ht' hg hrc hrt hmg).free_value hnf
        · have hans := lemma5_d_answer (hinv.1 (r, .nil) (by
            show _ ∈ Ξ; rw [e']; exact List.mem_cons_self))
          exact (template_value (mguTyped P.D) hU ha ht' hg hans.1 hans.2 hη).free_value hnf

/-- What does not depend on the state: the clauses whose variants are taken, the order, and the values of built-ins. -/
structure Program.Fixed (P : Program) (cls : Sym → List (List Var × Goal)) : Prop where
  preds : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs
  procs : ∀ q ys B, P.procVariant q ys B ↔ procVariants P.D q ys B
  interp : P.InterpGround
  order : P.OrderOk

/-- A value of a name-free type is not changed by a renaming. -/
theorem HasTy.ren_same {D : Decls} {v : Term} {τ : Ty} (h : HasTy D NCtx.empty Ctx.empty v τ) (hτ : τ.NameFree D) (ρ ν : Ren) :
    v.ren ρ ν = v := by
  rw [Term.ren_congr₂ (ρ' := Ren.id) (ν' := Ren.id) v (fun x hx => by rw [h.value] at hx; cases hx)
    (fun n hn => by rw [h.names_nameFree hτ] at hn; cases hn), Term.ren_id]

/-- Ground terms whose names are fixed are not changed by a renaming. -/
theorem Term.map_ren_same {r : List Term} {ρ ν : Ren} (hg : Term.varsL r = []) (hn : ∀ n, n ∈ Term.namesL r → ν.f n = n) :
    r.map (Term.ren ρ ν) = r := by
  rw [Term.map_ren_names_congr (ν' := Ren.id) hn, Term.map_ren_ground ρ hg]

/-- The answer at the head of the one stack is that of the other, with its names. -/
theorem Stack.Same.answer {ν : Ren} {r : List Term} {R Ξ' : Stack} (h : Stack.Same ν ((r, .nil) :: R) Ξ') (hg : Term.varsL r = []) :
    ∃ R', Ξ' = (r.map (Term.ren Ren.id ν), .nil) :: R' ∧ Stack.Same ν R R' := by
  cases Ξ' with
  | nil => exact h.elim
  | cons b R' =>
    obtain ⟨⟨π, e⟩, h⟩ := h
    refine ⟨R', ?_, h⟩
    rw [e]
    exact congrArg (· :: R') (Prod.ext (Term.map_ren_vars_congr (fun x hx => by rw [hg] at hx; cases hx)) rfl)

theorem Stack.Same.empty {ν : Ren} {Ξ' : Stack} (h : Stack.Same ν [] Ξ') : Ξ' = [] := by
  cases Ξ' with
  | nil => rfl
  | cons _ _ => exact h.elim

/-- (R-SEARCH) and the rules with which a search ends. -/
theorem Twins.search (H : Twins P Δ Δ' S S' Pis Pis' d) {cls : Sym → List (List Var × Goal)} (hF : P.Fixed cls) {i j : Ident} {W : Proc}
    {Ξ : Stack} {A : List Term} {t' t₁ t₂ : Task} {ℓ ℓ' : Label13} {Φ₁ Φ₂ : FStore} {M₁ M₂ : Name → Option MBox}
    (hi : S.T i = some ⟨W, .srch Ξ A⟩) (hi' : S'.T j = some t') (ht : Task.Same d.ν ⟨W, .srch Ξ A⟩ t') (hq : Ξ.Tame P.D) (h₁ : LStep13 P S o ⟨W, .srch Ξ A⟩ ℓ Φ₁ M₁ t₁) (h₂ : LStep13 P S' o' t' ℓ' Φ₂ M₂ t₂) :
    AgreeStep P d S ℓ ℓ' Φ₁ M₁ t₁ Φ₂ M₂ t₂ := by
  have F := H.left.searchFacts H.ok hi
  have fixed : ∀ n, P.D.ext n ≠ none → d.ν.f n = n := H.iso.ext
  obtain ⟨Γ, hty, _, hfr⟩ := H.apart hi
  have hty : Typed P.D VSet.empty Γ Δ (Pis i) W := hty
  have hfr : ∀ x, x ∈ W.bv ∨ x ∈ W.pvs → Γ x = none := hfr
  obtain ⟨ρ, β, hβ, hp, hs⟩ := H.pick hi hi' ht (Ξ.flatMap (fun b => Term.namesL b.1)) (fun n hn => by
    obtain ⟨b, hb, hn⟩ := List.mem_flatMap.mp hn
    exact (F.names b hb n (.inl hn)).elim (H.alloc_fn hi) (fun h => .inr (.inr (.inr h))))
  obtain ⟨W', s'⟩ := t'
  cases s' <;> first | exact hs.elim | skip
  rename_i Ξ' A'
  have F' := H.right.searchFacts H.ok hi'
  obtain ⟨hΞ, hA⟩ := hs
  have hp : W' = W.ren ρ β := hp
  -- the facts on an answer at the head
  have head : ∀ r R, Ξ = (r, .nil) :: R → Term.varsL r = [] ∧ (∀ n, n ∈ Term.namesL r → β.f n = d.ν.f n) ∧
      r.map (Term.ren Ren.id d.ν) = r.map (Term.ren ρ β) := by
    intro r R e
    have hr : ∀ n, n ∈ Term.namesL r → β.f n = d.ν.f n := fun n hn => hβ n (.inr (by
      rw [e]; exact List.mem_flatMap.mpr ⟨_, List.mem_cons_self, hn⟩))
    have hg := F.ground r R e
    exact ⟨hg, hr, (Term.map_ren_names_congr (fun n hn => (hr n hn).symm)).trans (Term.map_ren_vars_congr (fun x hx => by rw [hg] at hx; cases hx))⟩
  obtain ⟨rfl, rfl, rfl, c⟩ := h₁.of_srch
  obtain ⟨rfl, rfl, rfl, c'⟩ := h₂.of_srch
  rcases c with ⟨Ξ₁, hstep, rfl⟩ | ⟨p, ū, Q, r, R, θ, rfl, rfl, hθ, rfl⟩ | ⟨p, ū, Q₁, Q₂, r, R, θ, rfl, rfl, hθ, rfl⟩ |
    ⟨p, ū, Q₁, Q₂, rfl, rfl, rfl⟩ | ⟨u, t, p, ū, Q, r, R, η, rfl, rfl, hη, rfl⟩ | ⟨u, t, p, ū, Q, s, θ, rfl, rfl, hS, hθ, rfl⟩
  · -- the search goes on
    have hΞ' : ∀ r R', Ξ' ≠ (r, .nil) :: R' := by
      rintro r R' rfl
      obtain ⟨R, e, _⟩ := hΞ.symm.answer (F'.ground r R' rfl)
      subst e; exact hstep.not_answer
    have hΞ₀ : Ξ' ≠ [] := by rintro rfl; cases hΞ.symm.empty; exact hstep.not_nil
    rcases c' with ⟨Ξ₂, hstep', rfl⟩ | ⟨_, _, _, r, R', _, _, e, _⟩ | ⟨_, _, _, _, r, R', _, _, e, _⟩ | ⟨_, _, _, _, _, e, _⟩ |
      ⟨_, _, _, _, _, r, R', _, _, e, _⟩ | ⟨_, _, _, _, _, _, _, _, e, _⟩
    · obtain ⟨τs, hwm⟩ := F.moded
      have hstep := hstep.renN H.ok fixed (fun b hb => hwm b (List.mem_of_head? hb)) hq
      obtain ⟨hv', _⟩ := lemma6_a hF.preds H.ok.builtins hF.interp hΞ.variant (fun b hb => F'.apart b hb) hstep hstep'
      exact H.still ⟨ρ, β, fun n hn => hβ n (.inl hn), hp, hv'.same, hA⟩
    · exact (hΞ' r R' e).elim
    · exact (hΞ' r R' e).elim
    · exact (hΞ₀ e).elim
    · exact (hΞ' r R' e).elim
    · exact (hΞ₀ e).elim
  · -- R-ONCE-YES
    obtain ⟨g₁, g₂, g₃⟩ := head r R rfl
    obtain ⟨R', rfl, _⟩ := hΞ.answer g₁
    have hp : W' = .act (.once p (ū.map (Term.ren ρ β))) (Q.ren ρ β) := hp
    subst hp
    rcases c' with ⟨Ξ₂, hstep', _⟩ | ⟨_, _, _, r', R'', θ', e, e', hθ', rfl⟩ | ⟨_, _, _, _, _, _, _, e, _⟩ | ⟨_, _, _, _, e, _⟩ |
      ⟨_, _, _, _, _, _, _, _, e, _⟩ | ⟨_, _, _, _, _, _, _, e, _⟩
    · exact hstep'.not_answer.elim
    · cases e; cases e'
      cases hty with
      | once hqu _ =>
        refine H.still (Proc.Same.after (ρ := ρ) (β := β) hθ hθ' rfl g₃ (fun x hx => ⟨fun hn => ?_, by rw [g₁]; exact List.not_mem_nil⟩)
          (fun n hn => hβ n (.inl (by simp [Proc.fn, hn]))) (fun n hn => hβ n (.inl (by simp [Proc.fn, Action.names, hn]))) g₂).task
        obtain ⟨_, _, ha, _⟩ := hqu
        exact ha.vars_dom x hn (hfr x (hx.imp (fun hx => by simp [Proc.bv, hx]) (fun hx => List.mem_append_right _ hx)))
    all_goals cases e
  · -- R-IF-YES
    obtain ⟨g₁, g₂, g₃⟩ := head r R rfl
    obtain ⟨R', rfl, _⟩ := hΞ.answer g₁
    have hp : W' = .ite p (ū.map (Term.ren ρ β)) (Q₁.ren ρ β) (Q₂.ren ρ β) := hp
    subst hp
    rcases c' with ⟨Ξ₂, hstep', _⟩ | ⟨_, _, _, _, _, _, e, _⟩ | ⟨_, _, _, _, r', R'', θ', e, e', hθ', rfl⟩ | ⟨_, _, _, _, _, e, _⟩ |
      ⟨_, _, _, _, _, _, _, _, e, _⟩ | ⟨_, _, _, _, _, _, _, e, _⟩
    · exact hstep'.not_answer.elim
    · cases e
    · cases e; cases e'
      cases hty with
      | ite hqu _ _ =>
        refine H.still (Proc.Same.after (ρ := ρ) (β := β) hθ hθ' rfl g₃ (fun x hx => ⟨fun hn => ?_, by rw [g₁]; exact List.not_mem_nil⟩)
          (fun n hn => hβ n (.inl (by simp [Proc.fn, hn]))) (fun n hn => hβ n (.inl (by simp [Proc.fn, hn]))) g₂).task
        obtain ⟨_, _, ha, _⟩ := hqu
        exact ha.vars_dom x hn (hfr x (hx.imp (List.mem_append_left _) (List.mem_append_left _)))
    all_goals cases e
  · -- R-IF-NO
    cases hΞ.empty
    have hp : W' = .ite p (ū.map (Term.ren ρ β)) (Q₁.ren ρ β) (Q₂.ren ρ β) := hp
    subst hp
    rcases c' with ⟨Ξ₂, hstep', _⟩ | ⟨_, _, _, _, _, _, e, _⟩ | ⟨_, _, _, _, _, _, _, _, e, _⟩ | ⟨_, _, _, _, e, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, e, _⟩ | ⟨_, _, _, _, _, _, _, e, _⟩
    · exact hstep'.not_nil.elim
    · cases e
    · cases e
    · cases e
      exact H.still (Proc.Same.task ⟨ρ, β, fun n hn => hβ n (.inl (by simp [Proc.fn, hn])), rfl⟩)
    all_goals cases e
  · -- R-ALL-ANS
    obtain ⟨g₁, g₂, g₃⟩ := head r R rfl
    obtain ⟨R', rfl, hR⟩ := hΞ.answer g₁
    have hp₀ := hp
    have hp : W' = .act (.all .dfs (u.ren ρ β) (t.ren ρ β) p (ū.map (Term.ren ρ β))) (Q.ren ρ β) := hp
    subst hp
    rcases c' with ⟨Ξ₂, hstep', _⟩ | ⟨_, _, _, _, _, _, e, _⟩ | ⟨_, _, _, _, _, _, _, e, _⟩ | ⟨_, _, _, _, e, _⟩ |
      ⟨_, _, _, _, _, r', R'', η', e, e', hη', rfl⟩ | ⟨_, _, _, _, _, _, _, _, e, _⟩
    · exact hstep'.not_answer.elim
    · cases e
    · cases e
    · cases e
    · cases e; cases e'
      obtain ⟨τ, hnf, _, hval⟩ := F.value u t p ū Q rfl
      have hv := hval r R η rfl hη
      have e₁ : (t.ren ρ β).subst η' = (t.subst η).ren ρ β := by
        have hm := hη.ren₂ (ρ := ρ) (ν := β)
        rw [← g₃] at hm
        have hgr : ∀ v, v ∈ r.map (Term.ren Ren.id d.ν) → v.vars = [] := fun v hv => List.eq_nil_iff_forall_not_mem.mpr fun x hx => by
          have : x ∈ Term.varsL (r.map (Term.ren Ren.id d.ν)) := Term.mem_varsL.mpr ⟨v, hv, hx⟩
          rw [Term.varsL_renN, g₁] at this; cases this
        exact Term.subst_ren₂ t (fun x _ => by rw [← hm.app_eq hη' hgr, Subst.app_ren₂])
      refine H.still ⟨ρ, β, fun n hn => hβ n (.inl hn), hp₀, hR, ?_⟩
      rw [hA, e₁, hv.ren_same hnf, List.map_append, List.map_cons, List.map_nil, hv.ren_same hnf]
    · cases e
  · -- R-ALL-DONE
    cases hΞ.empty
    have hp : W' = .act (.all .dfs (u.ren ρ β) (t.ren ρ β) p (ū.map (Term.ren ρ β))) (Q.ren ρ β) := hp
    subst hp
    rcases c' with ⟨Ξ₂, hstep', _⟩ | ⟨_, _, _, _, _, _, e, _⟩ | ⟨_, _, _, _, _, _, _, e, _⟩ | ⟨_, _, _, _, e, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, e, _⟩ | ⟨_, _, _, _, _, s', θ', e, _, hS', hθ', rfl⟩
    · exact hstep'.not_nil.elim
    · cases e
    · cases e
    · cases e
    · cases e
    · cases e
      obtain ⟨τ, hnf, hval, _⟩ := F.value u t p ū Q rfl
      have eA : A' = A := by
        have hA : A' = A.map (Term.ren ρ d.ν) := hA
        rw [hA]
        exact (List.map_congr_left (g := id) (fun v hv => (hval v hv).ren_same hnf ρ d.ν)).trans (List.map_id _)
      subst eA
      have hord : P.StrictTotalOn (fun v => v ∈ A') := by
        obtain ⟨o₁, o₂⟩ := (hF.order τ).strictTotalOn
        exact ⟨fun v w hv hw => o₁ v w (hval v hv) (hval w hw), fun v w hv hw => o₂ v w (hval v hv) (hval w hw)⟩
      cases SetOf.unique hord hS hS'
      obtain ⟨ws, rfl, _, hws⟩ := hS
      have hw : ∀ w, w ∈ ws → w.vars = [] ∧ w.names = [] := fun w hw =>
        ⟨(hval w ((hws w).mp hw)).value, (hval w ((hws w).mp hw)).names_nameFree hnf⟩
      have sv : ∀ x, x ∉ Term.varsL [Term.setv ws] := fun x hx => by
        simp only [Term.varsL, List.append_nil] at hx
        obtain ⟨w, hw', hx⟩ := Term.mem_varsL.mp (show x ∈ Term.varsL ws from hx)
        rw [(hw w hw').1] at hx; cases hx
      have sn : Term.namesL ws = [] := Term.namesL_nil_of (fun w hw' => (hw w hw').2)
      have es : [Term.setv ws] = [Term.setv ws].map (Term.ren ρ β) := (Term.map_ren_same
        (List.eq_nil_iff_forall_not_mem.mpr sv) (fun n hn => by
          simp only [Term.namesL, Term.names, List.append_nil] at hn
          rw [sn] at hn; cases hn)).symm
      cases hty with
      | all hqu _ _ hd _ _ _ =>
        refine H.still (Proc.Same.after (ρ := ρ) (β := β) hθ hθ' rfl es (fun x hx => ⟨fun hn => ?_, sv x⟩)
          (fun n hn => hβ n (.inl (by simp [Proc.fn, hn]))) (fun n hn => hβ n (.inl ?_)) (fun n hn => ?_)).task
        · simp only [Term.varsL, List.append_nil] at hn
          exact hd.vars_dom x hn (hfr x (hx.imp (fun hx => by simp [Proc.bv, hx]) (fun hx => List.mem_append_right _ hx)))
        · simp only [Term.namesL, List.append_nil] at hn; simp [Proc.fn, Action.names, hn]
        · simp only [Term.namesL, Term.names, List.append_nil] at hn
          rw [sn] at hn; cases hn

/-! ### Bulk queries -/

/-- The answers of a bulk query are values of one name-free type. -/
theorem WTW13U.bulkValue {Pis : Ident → PCtx} (hP : P.Ok) (h : WTW13U P Δ S Pis) {i : Ident} {kd : AllKind} {u t : Term} {p : Ref}
    {ū : List Term} {Q : Proc} {s : Status} (hi : S.T i = some ⟨.act (.all kd u t (.user p) ū) Q, s⟩) :
    ∃ τ : Ty, τ.NameFree P.D ∧ ∀ v, BulkAns P t p.sym ū v → HasTy P.D NCtx.empty Ctx.empty v τ := by
  obtain ⟨Γ, hU, hty⟩ := (h.tasks i _ hi).proc
  have hty : Typed P.D VSet.empty Γ Δ (Pis i) (.act (.all kd u t (.user p) ū) Q) := hty
  cases hty with
  | @all _ Γ₁ _ _ _ _ _ τ _ _ _ hq' ht' hg hd hnf _ _ =>
    obtain ⟨sig, hs', ha, e⟩ := hq'
    rw [e] at ht' hg
    refine ⟨τ, hnf, ?_⟩
    rintro v ⟨ā, η, hā, hη, rfl⟩
    have hty := hP.bulkTyped p sig ā hs' hā
    have hrc : ∀ x, x ∉ Term.varsL ā := fun x hx => by
      obtain ⟨w, hw, hx⟩ := Term.mem_varsL.mp hx
      rw [hty.closed w hw] at hx; cases hx
    exact (template_value (mguTyped P.D) hU ha ht' hg hrc (hty.weaken_names (fun n σ hn => by rw [NCtx.empty_apply] at hn; cases hn)) hη).free_value hnf

/-- The rows of a bulk query have no variables and no names. -/
theorem WTW13U.bulkRow {Pis : Ident → PCtx} (hP : P.Ok) (h : WTW13U P Δ S Pis) {i : Ident} {kd : AllKind} {u t : Term} {p : Ref}
    {ū : List Term} {Q : Proc} {s : Status} (hi : S.T i = some ⟨.act (.all kd u t (.user p) ū) Q, s⟩) {ā : List Term}
    (hā : P.bulkExt p.sym ā) : Term.varsL ā = [] ∧ Term.namesL ā = [] := by
  obtain ⟨Γ, hU, hty⟩ := (h.tasks i _ hi).proc
  have hty : Typed P.D VSet.empty Γ Δ (Pis i) (.act (.all kd u t (.user p) ū) Q) := hty
  cases hty with
  | all hq' _ _ _ _ _ _ =>
    obtain ⟨sig, hs', _, _⟩ := hq'
    have hty := hP.bulkTyped p sig ā hs' hā
    refine ⟨List.eq_nil_iff_forall_not_mem.mpr fun x hx => ?_, hty.names_nil⟩
    obtain ⟨w, hw, hx⟩ := Term.mem_varsL.mp hx
    rw [hty.closed w hw] at hx; cases hx

/-- The bulk answers of the renamed query are those of the query. -/
theorem bulkAns_ren {ρ β : Ren} {t : Term} {p : Ref} {ū : List Term} {τ : Ty} (hnf : τ.NameFree P.D)
    (hrow : ∀ ā, P.bulkExt p.sym ā → Term.varsL ā = [] ∧ Term.namesL ā = [])
    (hval : ∀ v, BulkAns P t p.sym ū v → HasTy P.D NCtx.empty Ctx.empty v τ) {v : Term} :
    BulkAns P (t.ren ρ β) p.sym (ū.map (Term.ren ρ β)) v ↔ BulkAns P t p.sym ū v := by
  have same : ∀ {ρ β : Ren} {ā : List Term}, P.bulkExt p.sym ā → ā.map (Term.ren ρ β) = ā := fun hā =>
    Term.map_ren_same (hrow _ hā).1 (fun n hn => by rw [(hrow _ hā).2] at hn; cases hn)
  constructor
  · rintro ⟨ā, η, hā, hη, rfl⟩
    have hm := hη.ren₂ (ρ := ρ.inv) (ν := β.inv)
    rw [same hā, Term.map_ren_inv] at hm
    have hs : t.subst (η.ren₂ ρ.inv β.inv) = ((t.ren ρ β).subst η).ren ρ.inv β.inv := by
      have := Term.subst_ren₂ (ρ := ρ.inv) (ρ' := ρ.inv) (ν := β.inv) (σ := η) (σ' := η.ren₂ ρ.inv β.inv) (t.ren ρ β)
        (fun x _ => Subst.app_ren₂ η x)
      rwa [Term.ren_back] at this
    have hb : BulkAns P t p.sym ū (t.subst (η.ren₂ ρ.inv β.inv)) := ⟨ā, _, hā, hm, rfl⟩
    have e : (t.ren ρ β).subst η = t.subst (η.ren₂ ρ.inv β.inv) := by
      rw [← (hval _ hb).ren_same hnf ρ β, hs, Term.ren_forth]
    rw [e]; exact hb
  · intro hb
    have hv := hval v hb
    obtain ⟨ā, η, hā, hη, rfl⟩ := hb
    have hm := hη.ren₂ (ρ := ρ) (ν := β)
    rw [same hā] at hm
    refine ⟨ā, _, hā, hm, ?_⟩
    rw [Term.subst_ren₂ (ρ := ρ) (ρ' := ρ) (ν := β) t (fun x _ => Subst.app_ren₂ η x), hv.ren_same hnf]

/-- The set of a bulk query is the same in both states, and it has no variables and no names. -/
theorem Twins.bulkSet (H : Twins P Δ Δ' S S' Pis Pis' d) {cls : Sym → List (List Var × Goal)} (hF : P.Fixed cls) {i : Ident}
    {kd : AllKind} {u t : Term} {p : Ref} {ū : List Term} {Q : Proc} {st : Status} {ρ β : Ren} {s s' : Term}
    (hi : S.T i = some ⟨.act (.all kd u t (.user p) ū) Q, st⟩) (hS : SetOf P (BulkAns P t p.sym ū) s)
    (hS' : SetOf P (BulkAns P (t.ren ρ β) p.sym (ū.map (Term.ren ρ β))) s') : s' = s ∧ s.vars = [] ∧ s.names = [] := by
  obtain ⟨τ, hnf, hval⟩ := H.left.bulkValue H.ok hi
  have hS' : SetOf P (BulkAns P t p.sym ū) s' := SetOf.congr (fun v => bulkAns_ren hnf (fun ā hā => H.left.bulkRow H.ok hi hā) hval) hS'
  have hord : P.StrictTotalOn (BulkAns P t p.sym ū) := by
    obtain ⟨o₁, o₂⟩ := (hF.order τ).strictTotalOn
    exact ⟨fun v w hv hw => o₁ v w (hval v hv) (hval w hw), fun v w hv hw => o₂ v w (hval v hv) (hval w hw)⟩
  refine ⟨SetOf.unique hord hS' hS, ?_⟩
  obtain ⟨ws, rfl, _, hws⟩ := hS
  have hw : ∀ w, w ∈ ws → w.vars = [] ∧ w.names = [] := fun w hw =>
    ⟨(hval w ((hws w).mp hw)).value, (hval w ((hws w).mp hw)).names_nameFree hnf⟩
  refine ⟨List.eq_nil_iff_forall_not_mem.mpr fun x hx => ?_, Term.namesL_nil_of (fun w hw' => (hw w hw').2)⟩
  obtain ⟨w, hw', hx⟩ := Term.mem_varsL.mp (show x ∈ Term.varsL ws from hx)
  rw [(hw w hw').1] at hx; cases hx

/-- (R-GPU-ALL), (R-TAB-ALL). -/
theorem Twins.bulk (H : Twins P Δ Δ' S S' Pis Pis' d) {cls : Sym → List (List Var × Goal)} (hF : P.Fixed cls) {i : Ident}
    {kd : AllKind} {u t : Term} {p : Ref} {ū : List Term} {Q : Proc} {s : Term} {θ : Subst} {t' t₂ : Task} {ℓ' : Label13} {Φ₂ : FStore}
    {M₂ : Name → Option MBox} (hi : S.T i = some ⟨.act (.all kd u t (.user p) ū) Q, .run⟩)
    (ht : Task.Same d.ν ⟨.act (.all kd u t (.user p) ū) Q, .run⟩ t') (hkd : kd ≠ .dfs) (hS : SetOf P (BulkAns P t p.sym ū) s)
    (hθ : IsMgu θ [u] [s]) (h₂ : LStep13 P S' o' t' ℓ' Φ₂ M₂ t₂) : AgreeStep P d S .tau ℓ' S.Φ S.M ⟨Q.subst θ, .run⟩ Φ₂ M₂ t₂ := by
  obtain ⟨Γ, hty, _, hfr⟩ := H.apart hi
  have hty : Typed P.D VSet.empty Γ Δ (Pis i) (.act (.all kd u t (.user p) ū) Q) := hty
  obtain ⟨ρ, β, hβ, hp, hs⟩ := ht
  obtain ⟨W', s'⟩ := t'
  cases s' <;> first | exact hs.elim | skip
  have hp : W' = .act (.all kd (u.ren ρ β) (t.ren ρ β) (.user p) (ū.map (Term.ren ρ β))) (Q.ren ρ β) := hp
  subst hp
  cases h₂ with
  | send hv | sendBlk hv | out hv => cases hv
  | recv hv | recvEmpty hv | inp hv => cases hv
  | query hq => cases hq; exact (hkd rfl).elim
  | @bulkAll _ _ _ _ _ _ s' θ' _ hS' hθ' =>
    obtain ⟨rfl, sv, sn⟩ := H.bulkSet hF hi hS hS'
    have es : [s'] = [s'].map (Term.ren ρ β) := (Term.map_ren_same (by simp [Term.varsL, sv])
      (fun n hn => by simp [Term.namesL, sn] at hn)).symm
    cases hty with
    | all hqu _ _ hd _ _ _ =>
      refine H.still (Proc.Same.after (ρ := ρ) (β := β) hθ hθ' rfl es (fun x hx => ⟨fun hn => ?_, by simp [Term.varsL, sv]⟩)
        (fun n hn => hβ n (by simp [Proc.fn, hn])) (fun n hn => hβ n ?_) (fun n hn => by simp [Term.namesL, sn] at hn)).task
      · simp only [Term.varsL, List.append_nil] at hn
        exact hd.vars_dom x hn (hfr x (hx.imp (fun hx => by simp [Proc.bv, hx]) (fun hx => List.mem_append_right _ hx)))
      · simp only [Term.namesL, List.append_nil] at hn; simp [Proc.fn, Action.names, hn]

/-- (R-QUERY). -/
theorem Twins.query (H : Twins P Δ Δ' S S' Pis Pis' d) {W : Proc} {p : PredSym} {ū : List Term} {ot : Option Term} {t' t₂ : Task}
    {ℓ' : Label13} {Φ₂ : FStore} {M₂ : Name → Option MBox} (ht : Task.Same d.ν ⟨W, .run⟩ t') (hq : QForm W p ū ot)
    (h₂ : LStep13 P S' o' t' ℓ' Φ₂ M₂ t₂) : AgreeStep P d S .tau ℓ' S.Φ S.M ⟨W, .srch [rootBranch p ū] []⟩ Φ₂ M₂ t₂ := by
  obtain ⟨ρ, β, hβ, hp, hs⟩ := ht
  obtain ⟨W', s'⟩ := t'
  cases s' <;> first | exact hs.elim | skip
  obtain ⟨ot', hq'⟩ : ∃ ot', QForm W' p (ū.map (Term.ren ρ β)) ot' := by
    have hp : W' = W.ren ρ β := hp
    rw [hp]; cases hq <;> exact ⟨_, by constructor⟩
  have hne : ∀ kd u t (q : PredSym) vs Q, W' = .act (.all kd u t q vs) Q → kd = .dfs := by
    intro kd u t q vs Q e; subst e; cases hq'; rfl
  have en : ū.map (Term.ren ρ β) = ū.map (Term.ren ρ d.ν) := Term.map_ren_names_congr (fun n hn => hβ n (hq.names.1 n hn))
  cases h₂ with
  | query hq'' =>
    have e : ∀ {W : Proc} {p p' : PredSym} {ū ū' : List Term} {ot ot' : Option Term}, QForm W p ū ot → QForm W p' ū' ot' → p' = p ∧ ū' = ū := by
      intro W p p' ū ū' ot ot' h h'
      cases h <;> cases h' <;> exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := e hq' hq''
    refine H.still ⟨ρ, β, hβ, hp, ⟨⟨⟨ρ, ?_⟩, trivial⟩, rfl⟩⟩
    rw [en]; rfl
  | bulkAll hkd _ _ => exact (hkd (hne _ _ _ _ _ _ rfl)).elim
  | send hv | sendBlk hv | out hv => exact (hq'.no_send hv).elim
  | recv hv | recvEmpty hv | inp hv => exact (hq'.no_recv hv).elim
  | _ => cases hq'

/-! ### All rules of one task -/

/-- **The steps of one task correspond**, whatever rule it is; inputs are left out. -/
theorem Twins'.local (H : Twins' P Δ Δ' S S' Pis Pis' d) {cls : Sym → List (List Var × Goal)} (hF : P.Fixed cls) {i j : Ident}
    {t t' t₁ t₂ : Task} {ℓ ℓ' : Label13} {Φ₁ Φ₂ : FStore} {M₁ M₂ : Name → Option MBox} (hi : S.T i = some t) (hi' : S'.T j = some t')
    (ht : t.Same d.ν t') (hq : t.Tame P.D) (h₁ : LStep13 P S o t ℓ Φ₁ M₁ t₁)
    (h₂ : LStep13 P S' o' t' ℓ' Φ₂ M₂ t₂) (hin : ∀ c v, ℓ ≠ .inp c v) (hin' : ∀ c v, ℓ' ≠ .inp c v) :
    AgreeStep P d S ℓ ℓ' Φ₁ M₁ t₁ Φ₂ M₂ t₂ := by
  have h := h₁
  cases h₁ with
  | newc a _ => exact H.toTwins.newc hi ht a h₂
  | newce a b c e₁ e₂ e₃ _ _ _ => exact H.toTwins.newce hi ht a b c e₁ e₂ e₃ h₂
  | newf a _ => exact H.toTwins.newf hi ht a h₂
  | ex a b => exact H.toTwins.ex hi ht a b h₂
  | unify hθ => exact H.toTwins.unify hi ht hθ h₂
  | send hv | sendBlk hv | out hv => exact H.send hi hi' ht hv h h₂
  | recv hv | recvEmpty hv | inp hv => exact H.recv hi hi' ht hv h h₂ hin hin'
  | onRecv | onEmpty | onEnd | onIn => exact H.on hi hi' ht h h₂ hin hin'
  | bind _ hv => exact H.toTwins.bind ht hv h₂
  | waitReady | waitSusp => exact H.toTwins.wait hi hi' ht h h₂
  | wakeF => exact H.toTwins.wake (.inl ⟨_, rfl⟩) ht h h₂
  | wakeC => exact H.toTwins.wake (.inr (.inl ⟨_, rfl⟩)) ht h h₂
  | wakeB => exact H.toTwins.wake (.inr (.inr ⟨_, rfl⟩)) ht h h₂
  | proc hv hf hbn => exact H.toTwins.proc hF.procs hi hi' ht hv hf hbn h₂
  | query hqf => exact H.toTwins.query ht hqf h₂
  | search | onceYes | ifYes | ifNo | allAns | allDone => exact H.toTwins.search hF hi hi' ht (hq _ _ rfl) h h₂
  | bulkAll hkd hS hθ => exact H.toTwins.bulk hF hi ht hkd hS hθ h₂

/-! ### Errors -/

/-- The error that a task raises is the same in both states. -/
theorem Twins'.raises (H : Twins' P Δ Δ' S S' Pis Pis' d) {i j : Ident} {t t' : Task} {e e' : Err} (hi : S.T i = some t) (hi' : S'.T j = some t') (ht : t.Same d.ν t') (h₁ : Raises13 P S t e)
    (h₂ : Raises13 P S' t' e') : e' = e := by
  obtain ⟨ρ, β, hβ, hp, hs⟩ := ht
  obtain ⟨W, s⟩ := t
  obtain ⟨W', s'⟩ := t'
  have hp : W' = W.ren ρ β := hp
  have hβ : ∀ n, n ∈ W.fn → β.f n = d.ν.f n := hβ
  have hs : s.Same ρ d.ν s' := hs
  -- what a mark says
  have mark : ∀ {c c' k : Name} {mb mb' : MBox}, S.M c = some mb → mb.Base c k → S'.M c' = some mb' → mb'.Base c' (d.ν.f k) →
      mb'.mark = mb.mark := fun hc hk hc' hk' => by rw [(H.channel hc hk hc' hk').2]; rfl
  have recv : ∀ {Q₀ Q : Proc} {k c : Name} {x : Var} {ys : List Var} {mb : MBox}, W = Q₀ → Q₀.recvView = some (.name k, x, ys, Q) →
      S.M c = some mb → mb.Base c k → ∀ {Q₀' Q' : Proc} {k' c' : Name} {x' : Var} {ys' : List Var} {mb' : MBox}, W' = Q₀' →
      Q₀'.recvView = some (.name k', x', ys', Q') → S'.M c' = some mb' → mb'.Base c' k' → mb'.mark = mb.mark := by
    intro Q₀ Q k c x ys mb e hv hc hk Q₀' Q' k' c' x' ys' mb' e' hv' hc' hk'
    subst e; subst e'
    rw [hp, Proc.recvView_ren₂, hv] at hv'
    cases hv'
    refine mark hc hk hc' ?_
    rw [← hβ k ((Proc.recvView_rest hv).1 k (by simp [Term.names]))]; exact hk'
  cases h₁ with
  | unifyFail _ =>
    subst hp; cases s' <;> first | exact hs.elim | skip
    cases h₂ with
    | unifyFail => rfl
    | sendGone hv | recvEnd hv | recvEndErr hv => cases hv
  | @waitErr φ x Q e hφ =>
    subst hp; cases s' <;> first | exact hs.elim | skip
    cases h₂ with
    | waitErr hφ' =>
      rw [hβ φ (by simp [Proc.fn, Action.names, Term.names]), H.iso.Φ_some hφ] at hφ'
      cases hφ'; rfl
    | sendGone hv | recvEnd hv | recvEndErr hv => cases hv
  | onceNo =>
    subst hp; cases s' <;> first | exact hs.elim | skip
    cases h₂; rfl
  | allFail _ _ =>
    subst hp; cases s' <;> first | exact hs.elim | skip
    cases h₂; rfl
  | bulkFail _ _ _ =>
    subst hp; cases s' <;> first | exact hs.elim | skip
    cases h₂ with
    | bulkFail => rfl
    | sendGone hv | recvEnd hv | recvEndErr hv => cases hv
  | @sendGone Q₀ Q k c t ws mb hv _ _ _ =>
    have hv' := (congrArg Proc.sendView (show W' = W.ren ρ β from hp)).trans ((Proc.sendView_ren₂ ρ β W).trans (Option.map_eq_some_of hv))
    cases s' <;> first | exact hs.elim | skip
    cases h₂ with
    | sendGone _ => rfl
    | recvEnd hr => exact (Proc.views_apart hv' hr).elim
    | recvEndErr hr => exact (Proc.views_apart hv' hr).elim
    | _ => cases hv'
  | recvEnd hv hc hk _ _ hm =>
    have hv₀ := hv
    have hv' := (congrArg Proc.recvView (show W' = W.ren ρ β from hp)).trans ((Proc.recvView_ren₂ ρ β W).trans (Option.map_eq_some_of hv))
    cases s' <;> first | exact hs.elim | skip
    cases h₂ with
    | sendGone hr => exact (Proc.views_apart hr hv').elim
    | recvEnd => rfl
    | recvEndErr hr hc' hk' _ _ hm' => rw [recv rfl hv₀ hc hk rfl hr hc' hk', hm] at hm'; cases hm'
    | _ => cases hv'
  | recvEndErr hv hc hk _ _ hm =>
    have hv₀ := hv
    have hv' := (congrArg Proc.recvView (show W' = W.ren ρ β from hp)).trans ((Proc.recvView_ren₂ ρ β W).trans (Option.map_eq_some_of hv))
    cases s' <;> first | exact hs.elim | skip
    cases h₂ with
    | sendGone hr => exact (Proc.views_apart hr hv').elim
    | recvEnd hr hc' hk' _ _ hm' => rw [recv rfl hv₀ hc hk rfl hr hc' hk', hm] at hm'; cases hm'
    | recvEndErr hr hc' hk' _ _ hm' => rw [recv rfl hv₀ hc hk rfl hr hc' hk', hm] at hm'; cases hm'; rfl
    | _ => cases hv'
  | @onErr k c x ys Q₁ Q₂ mb e hc hk _ _ hm =>
    subst hp; cases s' <;> first | exact hs.elim | skip
    cases h₂ with
    | sendGone hv | recvEnd hv | recvEndErr hv => cases hv
    | onErr hc' hk' _ _ hm' =>
      rw [hβ k (by simp [Proc.fn, Term.names])] at hk'
      rw [mark hc hk hc' hk', hm] at hm'; cases hm'; rfl

theorem Cap.mem_pvars_ren {ρ β : Ren} {ys : List Var} {w : Cap} : w.ren ρ β ∈ (ys.map ρ.f).map Cap.pvar ↔ w ∈ ys.map Cap.pvar := by
  have e : (ys.map ρ.f).map Cap.pvar = (ys.map Cap.pvar).map (Cap.ren ρ β) := by rw [List.map_map, List.map_map]; rfl
  rw [e]
  constructor
  · intro h
    obtain ⟨v, hv, e⟩ := List.mem_map.mp h
    rw [← Cap.ren_inj ρ β e]; exact hv
  · exact List.mem_map_of_mem

theorem Action.caps_ren₂ (ρ β : Ren) (a : Action) : (a.ren ρ β).caps = a.caps.map (Cap.ren ρ β) := by
  have hes : ∀ es : List Actual, Actual.caps (es.map (Actual.ren ρ β)) = (Actual.caps es).map (Cap.ren ρ β) := by
    intro es
    induction es with
    | nil => rfl
    | cons e es ih => cases e <;> simp [Actual.ren, Actual.caps, ih]
  cases a <;> simp [Action.ren, Action.caps, hes]

theorem List.filter_map_of {α β : Type} {f : α → β} {p : α → Bool} {q : β → Bool} (h : ∀ a, q (f a) = p a) (l : List α) :
    (l.map f).filter q = (l.filter p).map f := by
  rw [List.filter_map]
  exact congrArg (List.map f) (List.filter_congr (fun a _ => h a))

/-- The capabilities of a renamed process are the renamed ones. -/
theorem Proc.fcaps_ren₂ (ρ β : Ren) : ∀ Q : Proc, (Q.ren ρ β).fcaps = Q.fcaps.map (Cap.ren ρ β)
  | .nil => rfl
  | .act a Q => by
    have ha : (a.ren ρ β).caps = a.caps.map (Cap.ren ρ β) := Action.caps_ren₂ ρ β a
    simp only [Proc.ren, Proc.fcaps, ha, Proc.fcaps_ren₂ ρ β Q, List.map_append]
  | .ite _ _ P Q | .par P Q => by simp only [Proc.ren, Proc.fcaps, Proc.fcaps_ren₂ ρ β P, Proc.fcaps_ren₂ ρ β Q, List.map_append]
  | .newc _ _ _ P | .ex _ _ P | .newce _ _ _ _ _ P => Proc.fcaps_ren₂ ρ β P
  | .newf φ _ P => by
    simp only [Proc.ren, Proc.fcaps, Proc.fcaps_ren₂ ρ β P]
    refine List.filter_map_of (fun w => ?_) _
    have : w.ren ρ β = .fut (β.f φ) ↔ w = .fut φ := ⟨fun e => Cap.ren_inj ρ β (v := .fut φ) e, fun e => by rw [e]; rfl⟩
    simp [this]
  | .recvc _ _ ys P => by
    simp only [Proc.ren, Proc.fcaps, Proc.fcaps_ren₂ ρ β P]
    exact List.filter_map_of (fun w => by simp only [Cap.mem_pvars_ren]) _
  | .on _ _ ys P Q => by
    simp only [Proc.ren, Proc.fcaps, Proc.fcaps_ren₂ ρ β P, Proc.fcaps_ren₂ ρ β Q, List.map_append]
    congr 1
    exact List.filter_map_of (fun w => by simp only [Cap.mem_pvars_ren]) _

/-- The futures that a failing task leaves. -/
theorem Twins.poison (H : Twins P Δ Δ' S S' Pis Pis' d) {i j : Ident} {t t' : Task} (hi : S.T i = some t) (hi' : S'.T j = some t')
    (ht : t.Same d.ν t') (e : Err) :
    ∀ φ, poison S'.Φ t'.proc e (d.ν.f φ) = (StreamLog.poison S.Φ t.proc e φ).map (FutVal.ren d.ν) := by
  intro φ
  obtain ⟨Γ, _, hty⟩ := (H.left.tasks i t hi).proc
  have own : ∀ ψ, ψ ∈ t.proc.futCaps → Alloc13 P S ψ := fun ψ hψ => by
    have h := (lemma2_iii hty (.fut ψ)).mp (Proc.mem_futCaps.mp hψ)
    obtain ⟨τ, hτ⟩ := Option.ne_none_iff_exists'.mp h
    exact .inl (by rw [(H.left.taskOwn i ψ τ hτ).1]; exact Option.some_ne_none _)
  obtain ⟨ρ, β, hβ, hp, _⟩ := H.pick hi hi' ht t.proc.futCaps own
  have key : Cap.fut (d.ν.f φ) ∈ t'.proc.fcaps ↔ Cap.fut φ ∈ t.proc.fcaps := by
    rw [hp, Proc.fcaps_ren₂, List.mem_map]
    constructor
    · rintro ⟨w, hw, e⟩
      cases w with
      | pvar y => cases e
      | fut ψ =>
        have e : β.f ψ = d.ν.f φ := Cap.fut.inj e
        rw [hβ ψ (.inr (Proc.mem_futCaps.mpr hw))] at e
        rw [← d.ν.f_inj e]; exact hw
    · intro hw
      exact ⟨_, hw, congrArg Cap.fut (hβ φ (.inr (Proc.mem_futCaps.mpr hw)))⟩
  unfold StreamLog.poison
  by_cases hc : Cap.fut φ ∈ t.proc.fcaps
  · rw [ite_eq_left hc, ite_eq_left (key.mpr hc)]; rfl
  · rw [ite_eq_right hc, ite_eq_right (fun hn => hc (key.mp hn)), H.iso.Φ]

/-- The channels that a failing task marks. -/
theorem Iso.markM {D : Decls} (h : Iso D d S S') {t t' : Task} (ht : t.Same d.ν t') (e : Err) :
    ∀ c, markM S'.M t'.proc e (d.ν.f c) = (StreamLog.markM S.M t.proc e c).map (MBox.ren d.ν) := by
  classical
  intro c
  have key : ∀ n, d.ν.f n ∈ t'.proc.fn ↔ n ∈ t.proc.fn := fun n => by rw [ht.fn, d.ν.mem_map_iff, d.ν.gf]
  have un : ∀ (M : Name → Option MBox) (Q : Proc) c, StreamLog.markM M Q e c = (M c).map (fun mb =>
      if mb.mark = none ∧ (c ∈ Q.fn ∨ ∃ cp cm, mb.ends = some (cp, cm) ∧ cp ∈ Q.fn) then { mb with mark := some e } else mb) := by
    intro M Q c; unfold StreamLog.markM; congr
  rw [un, un, h.M, Option.map_map, Option.map_map]
  cases S.M c with
  | none => rfl
  | some mb =>
    simp only [Option.map_some, Function.comp]
    have hc : ((mb.ren d.ν).mark = none ∧ (d.ν.f c ∈ t'.proc.fn ∨ ∃ cp cm, (mb.ren d.ν).ends = some (cp, cm) ∧ cp ∈ t'.proc.fn)) ↔
        (mb.mark = none ∧ (c ∈ t.proc.fn ∨ ∃ cp cm, mb.ends = some (cp, cm) ∧ cp ∈ t.proc.fn)) := by
      refine and_congr Iff.rfl (or_congr (key c) ⟨?_, ?_⟩)
      · rintro ⟨cp, cm, he, hn⟩
        obtain ⟨⟨a, b⟩, e₁, e₂⟩ := Option.map_eq_some_iff.mp he
        cases e₂
        exact ⟨a, b, e₁, (key a).mp hn⟩
      · rintro ⟨cp, cm, he, hn⟩
        exact ⟨_, _, ends_ren he, (key cp).mpr hn⟩
    by_cases hm : mb.mark = none ∧ (c ∈ t.proc.fn ∨ ∃ cp cm, mb.ends = some (cp, cm) ∧ cp ∈ t.proc.fn)
    · rw [ite_eq_left hm, ite_eq_left (hc.mpr hm)]; rfl
    · rw [ite_eq_right hm, ite_eq_right (fun hn => hm (hc.mp hn))]

theorem Iso.anc_iff {D : Decls} (h : Iso D d S S') {g g' : GName} : Anc S' (d.γ.f g) (d.γ.f g') ↔ Anc S g g' :=
  ⟨fun ha => by
    have := h.symm.anc ha
    rwa [show d.inv.γ.f (d.γ.f g) = g from d.γ.gf g, show d.inv.γ.f (d.γ.f g') = g' from d.γ.gf g'] at this, h.anc⟩

/-- The groups that an error marks. -/
theorem Iso.markG {D : Decls} (h : Iso D d S S') (g : GName) (e : Err) :
    ∀ h', markG S' (d.γ.f g) e (d.γ.f h') = (StreamLog.markG S g e h').map (GEntry.ren d.γ d.ν) := by
  classical
  intro h'
  have un : ∀ (S : State13) g h', StreamLog.markG S g e h' = (S.G h').map (fun ge =>
      if h' = g then { ge with mark := some e }
      else if Anc S h' g ∧ ge.mark = none then { ge with mark := some .aborted } else ge) := by
    intro S g h'; unfold StreamLog.markG; congr
  rw [un, un, h.G, Option.map_map, Option.map_map]
  cases S.G h' with
  | none => rfl
  | some ge =>
    simp only [Option.map_some, Function.comp]
    by_cases e₁ : h' = g
    · subst e₁; rw [ite_eq_left rfl, ite_eq_left rfl]; rfl
    · rw [ite_eq_right e₁, ite_eq_right (fun hn => e₁ (d.γ.f_inj hn))]
      have hm : (ge.ren d.γ d.ν).mark = ge.mark := rfl
      by_cases e₂ : Anc S h' g ∧ ge.mark = none
      · rw [ite_eq_left e₂, ite_eq_left ⟨h.anc e₂.1, hm.trans e₂.2⟩]; rfl
      · rw [ite_eq_right e₂, ite_eq_right (fun hn => e₂ ⟨h.anc_iff.mp hn.1, hm.symm.trans hn.2⟩)]

/-! ### New tasks and new groups -/

/-- **The renaming of tasks and groups can be changed where there is none.** -/
theorem Iso.changeIds {D : Decls} (h : Iso D d S S') (hg : ∀ i t g, S.T i = some t → S.grp i = some g → S.G g ≠ none)
    (hp : ∀ g ge p, S.G g = some ge → ge.parent = some p → S.G p ≠ none) {π γ : Ren} (hπ : ∀ i, S.T i ≠ none → π.f i = d.π.f i)
    (hγ : ∀ g, S.G g ≠ none → γ.f g = d.γ.f g) : Iso D { d with π := π, γ := γ } S S' where
  ext := h.ext
  Φ := h.Φ
  M := h.M
  T := fun i => by
    show Option.Rel _ (S.T i) (S'.T (π.f i))
    cases e : S.T i with
    | some t => rw [hπ i (by rw [e]; exact Option.some_ne_none _), ← e]; exact h.T i
    | none =>
      cases e' : S'.T (π.f i) with
      | none => exact .none
      | some t' =>
        exfalso
        obtain ⟨t, ht, _⟩ := h.symm.T_some e'
        have h₁ := hπ _ (by rw [ht]; exact Option.some_ne_none _)
        have h₂ : d.π.f (d.inv.π.f (π.f i)) = π.f i := d.π.fg _
        rw [h₂] at h₁
        rw [π.f_inj h₁, e] at ht; cases ht
  G := fun g => by
    show S'.G (γ.f g) = (S.G g).map (GEntry.ren γ d.ν)
    cases e : S.G g with
    | some ge =>
      rw [hγ g (by rw [e]; exact Option.some_ne_none _), h.G, e]
      simp only [Option.map_some, GEntry.ren]
      cases e' : ge.parent with
      | none => rfl
      | some p => simp only [Option.map_some, hγ p (hp g ge p e e')]
    | none =>
      cases e' : S'.G (γ.f g) with
      | none => rfl
      | some ge' =>
        exfalso
        have hg := h.symm.G_some e'
        have h₁ := hγ _ (by rw [hg]; exact Option.some_ne_none _)
        have h₂ : d.γ.f (d.inv.γ.f (γ.f g)) = γ.f g := d.γ.fg _
        rw [h₂] at h₁
        rw [γ.f_inj h₁, e] at hg; cases hg
  grp := fun i hi => by
    show S'.grp (π.f i) = (S.grp i).map γ.f
    rw [hπ i hi, h.grp i hi]
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hi
    cases e : S.grp i with
    | none => rfl
    | some g => simp only [Option.map_some, hγ g (hg i t g ht e)]

/-- The parent of a group is a group. -/
theorem WTW13U.parent {Pis : Ident → PCtx} (h : WTW13U P Δ S Pis) : ∀ g ge p, S.G g = some ge → ge.parent = some p → S.G p ≠ none := by
  intro g ge p hg hp
  cases h.grpTop g ge hg with
  | top hg' hp' => rw [hg] at hg'; cases hg'; rw [hp] at hp'; cases hp'
  | up hg' hp' hr =>
    rw [hg] at hg'; cases hg'; rw [hp] at hp'; cases hp'
    cases hr with
    | top h' _ => rw [h']; exact Option.some_ne_none _
    | up h' _ _ => rw [h']; exact Option.some_ne_none _

/-- A task put in, or taken out, in both states. -/
theorem setAt_rel {α β : Type} {R : α → β → Prop} {π : Ren} {f : Nat → Option α} {g : Nat → Option β}
    (h : ∀ n, Option.Rel R (f n) (g (π.f n))) (i : Nat) {x : Option α} {y : Option β} (hx : Option.Rel R x y) :
    ∀ n, Option.Rel R (setAt f i x n) (setAt g (π.f i) y (π.f n)) := by
  intro n
  unfold setAt
  by_cases e : n = i
  · subst e; rw [ite_eq_left rfl, ite_eq_left rfl]; exact hx
  · rw [ite_eq_right (fun e' => e (π.f_inj e')), ite_eq_right e]; exact h n

/-! ### All rules of a state -/

/-- Whether the label is that of an error. -/
def Label13.isErr : Label13 → Bool
  | .err _ => true
  | .caught _ => true
  | _ => false

/-- The forms of a task that the rules on several tasks are for. -/
def Task.form : Task → Nat
  | ⟨.nil, .run⟩ => 0
  | ⟨.par _ _, .run⟩ => 1
  | ⟨.act (.spawn _ _) _, .run⟩ => 2
  | ⟨.act (.group _ _ _) _, .run⟩ => 3
  | _ => 4

theorem Task.Same.form {ν : Ren} {t t' : Task} (h : t.Same ν t') : t'.form = t.form := by
  obtain ⟨ρ, β, _, hp, hs⟩ := h
  obtain ⟨Q, s⟩ := t
  obtain ⟨Q', s'⟩ := t'
  have hp : Q' = Q.ren ρ β := hp
  subst hp
  cases s <;> cases s' <;> first | exact hs.elim | skip
  · cases Q with
    | act a Q => cases a <;> rfl
    | _ => rfl
  all_goals
    cases Q with
    | act a Q => cases a <;> rfl
    | _ => rfl

theorem LStep13.form {S : State13} {t t₁ : Task} {ℓ : Label13} {Φ : FStore} {M : Name → Option MBox} (h : LStep13 P S o t ℓ Φ M t₁) :
    t.form = 4 ∧ ℓ.isErr = false := by
  have hs : ∀ {Q₀ : Proc} {x}, Q₀.sendView = some x → Task.form ⟨Q₀, .run⟩ = 4 := by
    intro Q₀ x hv
    cases Q₀ with
    | act a Q => cases a <;> first | rfl | cases hv
    | _ => cases hv
  have hr : ∀ {Q₀ : Proc} {x}, Q₀.recvView = some x → Task.form ⟨Q₀, .run⟩ = 4 := by
    intro Q₀ x hv
    cases Q₀ with
    | act a Q => cases a <;> first | rfl | cases hv
    | recvc => rfl
    | _ => cases hv
  have hst : ∀ {Q : Proc} {s : Status}, s ≠ .run → Task.form ⟨Q, s⟩ = 4 := by
    intro Q s h
    cases s with
    | run => exact (h rfl).elim
    | _ => cases Q with
      | act a Q => cases a <;> rfl
      | _ => rfl
  cases h with
  | send hv | sendBlk hv | out hv => exact ⟨hs hv, rfl⟩
  | recv hv | recvEmpty hv | inp hv => exact ⟨hr hv, rfl⟩
  | query hq => cases hq <;> exact ⟨rfl, rfl⟩
  | search => exact ⟨hst (by intro h; cases h), rfl⟩
  | wakeF | wakeC | wakeB => exact ⟨hst (by intro h; cases h), rfl⟩
  | _ => exact ⟨rfl, rfl⟩

/-- **What one rule does to a state it does to the other**: with the same label, the states after it are the same up to renaming. Left out are
inputs; and it has to be said of both whether they are errors (R-SEND and R-SEND-GONE may both be possible). -/
theorem Twins'.rule (H : Twins' P Δ Δ' S S' Pis Pis' d) {cls : Sym → List (List Var × Goal)} (hF : P.Fixed cls) {i : Ident}
    {ℓ ℓ' : Label13} {U U' : State13} (hq : ∀ i t, S.T i = some t → t.Tame P.D)
    (h₁ : Rule13 P S ℓ i U) (h₂ : Rule13 P S' ℓ' (d.π.f i) U') (hk : ℓ.isErr = ℓ'.isErr) (hin : ∀ c v, ℓ ≠ .inp c v)
    (hin' : ∀ c v, ℓ' ≠ .inp c v) : ℓ' = ℓ ∧ ∃ d' : Maps, Iso P.D d' U U' := by
  have some_ne : ∀ {α : Type} {o : Option α} {a : α}, o = some a → o ≠ none := fun h => by rw [h]; exact Option.some_ne_none _
  have tasks : ∀ {i : Ident} {t₁ t₁' : Task} {T : Tasks}, S.T i = some t₁ → T = setAt S.T i (some t₁') → ∀ n, T n ≠ none → S.T n ≠ none := by
    intro i t₁ t₁' T hi e n hn hn'
    subst e
    by_cases h : n = i
    · subst h; rw [hi] at hn'; cases hn'
    · rw [setAt_other _ _ h] at hn; exact hn hn'
  have tasks' : ∀ {i : Ident} n, setAt S.T i none n ≠ none → S.T n ≠ none := by
    intro i n hn hn'
    by_cases h : n = i
    · subst h; rw [setAt_same] at hn; exact hn rfl
    · rw [setAt_other _ _ h] at hn; exact hn hn'
  have errk : ∀ {t t' : Task} {e e'}, S.T i = some t → S'.T (d.π.f i) = some t' → Raises13 P S t e → Raises13 P S' t' e' → e' = e := by
    intro t t' e e' hi hi' hr hr'
    obtain ⟨t'', hi'', ht⟩ := H.iso.T_some hi
    rw [hi''] at hi'; cases hi'
    exact H.raises hi hi'' ht hr hr'
  cases h₁ with
  | @«local» _ t _ Φ₁ M₁ t₁ hi hnd hl =>
    obtain ⟨t', hi', ht⟩ := H.iso.T_some hi
    obtain ⟨f₄, hne⟩ := hl.form
    have f₄' : t'.form = 4 := ht.form.trans f₄
    have hnd' : ¬ Doomed S' (d.π.f i) := fun hn => hnd ((H.iso.doomed_iff hi).mp hn)
    cases h₂ with
    | @«local» _ t'' _ Φ₂ M₂ t₂ hi'' _ hl' =>
      rw [hi'] at hi''; cases hi''
      obtain ⟨e, ν, hν, m⟩ := H.local hF hi hi' ht (hq _ _ hi) hl hl' hin hin'
      have h' := H.iso.change (H.left.tidy H.ok) hν
      exact ⟨e, { d with ν := ν }, h'.ext, m.Φ, m.M, setAt_rel h'.T i (.some m.t), h'.G, fun n hn => h'.grp n (tasks hi rfl n hn)⟩
    | done hi'' | par hi'' | spawn hi'' | group hi'' => rw [hi'] at hi''; cases hi''; cases f₄'
    | error | caught => rw [hne] at hk; cases hk
    | wakeDoomed _ _ hd | kill _ _ hd => exact (hnd' hd).elim
  | done hi hnd =>
    obtain ⟨t', hi', ht⟩ := H.iso.T_some hi
    have f₄' := ht.form
    have hnd' : ¬ Doomed S' (d.π.f i) := fun hn => hnd ((H.iso.doomed_iff hi).mp hn)
    cases h₂ with
    | «local» hi'' _ hl' => rw [hi'] at hi''; cases hi''; rw [hl'.form.1] at f₄'; cases f₄'
    | done _ _ =>
      exact ⟨rfl, d, H.iso.ext, H.iso.Φ, H.iso.M, setAt_rel H.iso.T i .none, H.iso.G, fun n hn => H.iso.grp n (tasks' n hn)⟩
    | par hi'' | spawn hi'' | group hi'' => rw [hi'] at hi''; cases hi''; cases f₄'
    | error | caught => cases hk
    | wakeDoomed _ _ hd | kill _ _ hd => exact (hnd' hd).elim
  | @par _ j k Q₁ Q₂ hi hnd hj hk₀ hjk =>
    obtain ⟨t', hi', ht⟩ := H.iso.T_some hi
    have f₄' := ht.form
    have hnd' : ¬ Doomed S' (d.π.f i) := fun hn => hnd ((H.iso.doomed_iff hi).mp hn)
    obtain ⟨ρ, β, hβ, hp, hs⟩ := ht
    obtain ⟨W', s'⟩ := t'
    cases s' <;> first | exact hs.elim | skip
    have hp : W' = .par (Q₁.ren ρ β) (Q₂.ren ρ β) := hp
    subst hp
    cases h₂ with
    | «local» hi'' _ hl' => rw [hi'] at hi''; cases hi''; rw [hl'.form.1] at f₄'; cases f₄'
    | done hi'' | spawn hi'' | group hi'' => rw [hi'] at hi''; cases hi''
    | error | caught => cases hk
    | wakeDoomed _ _ hd | kill _ _ hd => exact (hnd' hd).elim
    | @par _ j' k' _ _ hi'' _ hj' hk' hjk' =>
      rw [hi'] at hi''; cases hi''
      obtain ⟨π₁, a₁, b₁⟩ := Ren.set_one d.π j j'
      obtain ⟨π, a₂, b₂⟩ := Ren.set_one π₁ k k'
      have old₁ : ∀ n, S.T n ≠ none → π₁.f n = d.π.f n := fun n hn => b₁ n (fun e => hn (e ▸ hj)) (fun e => by
        obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hn
        obtain ⟨_, ht', _⟩ := H.iso.T_some ht
        rw [e, hj'] at ht'; cases ht')
      have old : ∀ n, S.T n ≠ none → π.f n = d.π.f n := fun n hn => by
        rw [b₂ n (fun e => hn (e ▸ hk₀)) (fun e => ?_), old₁ n hn]
        rw [old₁ n hn] at e
        obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hn
        obtain ⟨_, ht', _⟩ := H.iso.T_some ht
        rw [e, hk'] at ht'; cases ht'
      have ej : π.f j = j' := by rw [b₂ j hjk (by rw [a₁]; exact hjk'), a₁]
      have ei := old i (some_ne hi)
      have h' := H.iso.changeIds H.left.grpOfTask H.left.parent old (fun g _ => rfl)
      have s₁ : Task.Same d.ν ⟨Q₁, .run⟩ ⟨Q₁.ren ρ β, .run⟩ := (Proc.Same.rest hβ (fun n hn => by simp [Proc.fn, hn])).task
      have s₂ : Task.Same d.ν ⟨Q₂, .run⟩ ⟨Q₂.ren ρ β, .run⟩ := (Proc.Same.rest hβ (fun n hn => by simp [Proc.fn, hn])).task
      refine ⟨rfl, _, h'.ext, h'.Φ, h'.M, ?_, h'.G, fun n hn => ?_⟩
      · rw [← ej, ← a₂, ← ei]
        exact setAt_rel (π := π) (setAt_rel (π := π) (setAt_rel (π := π) h'.T i .none) j (.some s₁)) k (.some s₂)
      · show setAt (setAt S'.grp j' (S'.grp (d.π.f i))) k' (S'.grp (d.π.f i)) (π.f n) = (setAt (setAt S.grp j (S.grp i)) k (S.grp i) n).map d.γ.f
        have gi : S'.grp (d.π.f i) = (S.grp i).map d.γ.f := H.iso.grp i (some_ne hi)
        by_cases e₁ : n = k
        · subst e₁; rw [a₂, setAt_same, setAt_same, gi]
        · have e₁' : π.f n ≠ k' := fun e => e₁ (π.f_inj (e.trans a₂.symm))
          rw [setAt_other _ _ e₁, setAt_other _ _ e₁']
          by_cases e₂ : n = j
          · subst e₂; rw [ej, setAt_same, setAt_same, gi]
          · have e₂' : π.f n ≠ j' := fun e => e₂ (π.f_inj (e.trans ej.symm))
            rw [setAt_other _ _ e₂, setAt_other _ _ e₂']
            have hn : setAt (setAt (setAt S.T i none) j (some ⟨Q₁, .run⟩)) k (some ⟨Q₂, .run⟩) n ≠ none := hn
            rw [setAt_other _ _ e₁, setAt_other _ _ e₂] at hn
            exact h'.grp n (tasks' n hn)
  | @spawn _ j q es Q hi hnd hj =>
    obtain ⟨t', hi', ht⟩ := H.iso.T_some hi
    have f₄' := ht.form
    have hnd' : ¬ Doomed S' (d.π.f i) := fun hn => hnd ((H.iso.doomed_iff hi).mp hn)
    obtain ⟨ρ, β, hβ, hp, hs⟩ := ht
    obtain ⟨W', s'⟩ := t'
    cases s' <;> first | exact hs.elim | skip
    have hp : W' = .act (.spawn q (es.map (Actual.ren ρ β))) (Q.ren ρ β) := hp
    subst hp
    cases h₂ with
    | «local» hi'' _ hl' => rw [hi'] at hi''; cases hi''; rw [hl'.form.1] at f₄'; cases f₄'
    | done hi'' | par hi'' | group hi'' => rw [hi'] at hi''; cases hi''
    | error | caught => cases hk
    | wakeDoomed _ _ hd | kill _ _ hd => exact (hnd' hd).elim
    | @spawn _ j' _ _ _ hi'' _ hj' =>
      rw [hi'] at hi''; cases hi''
      obtain ⟨π, a₁, b₁⟩ := Ren.set_one d.π j j'
      have old : ∀ n, S.T n ≠ none → π.f n = d.π.f n := fun n hn => b₁ n (fun e => hn (e ▸ hj)) (fun e => by
        obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hn
        obtain ⟨_, ht', _⟩ := H.iso.T_some ht
        rw [e, hj'] at ht'; cases ht')
      have ei := old i (some_ne hi)
      have h' := H.iso.changeIds H.left.grpOfTask H.left.parent old (fun g _ => rfl)
      have s₁ : Task.Same d.ν ⟨Q, .run⟩ ⟨Q.ren ρ β, .run⟩ := (Proc.Same.rest hβ (fun n hn => by simp [Proc.fn, hn])).task
      have s₂ : Task.Same d.ν ⟨.act (.call q es) .nil, .run⟩ ⟨.act (.call q (es.map (Actual.ren ρ β))) .nil, .run⟩ :=
        ⟨ρ, β, fun n hn => hβ n (by simp [Proc.fn, Action.names] at hn ⊢; exact .inl hn), rfl, trivial⟩
      refine ⟨rfl, _, h'.ext, h'.Φ, h'.M, ?_, h'.G, fun n hn => ?_⟩
      · rw [← a₁, ← ei]
        exact setAt_rel (π := π) (setAt_rel (π := π) h'.T i (.some s₁)) j (.some s₂)
      · show setAt S'.grp j' (S'.grp (d.π.f i)) (π.f n) = (setAt S.grp j (S.grp i) n).map d.γ.f
        by_cases e₂ : n = j
        · subst e₂; rw [a₁, setAt_same, setAt_same]; exact H.iso.grp i (some_ne hi)
        · have e₂' : π.f n ≠ j' := fun e => e₂ (π.f_inj (e.trans a₁.symm))
          rw [setAt_other _ _ e₂, setAt_other _ _ e₂']
          have hn : setAt (setAt S.T i (some ⟨Q, .run⟩)) j (some ⟨.act (.call q es) .nil, .run⟩) n ≠ none := hn
          rw [setAt_other _ _ e₂] at hn
          exact h'.grp n (tasks hi rfl n hn)
  | @group _ j g φ q es Q hi hnd hj hg =>
    obtain ⟨t', hi', ht⟩ := H.iso.T_some hi
    have f₄' := ht.form
    have hnd' : ¬ Doomed S' (d.π.f i) := fun hn => hnd ((H.iso.doomed_iff hi).mp hn)
    obtain ⟨ρ, β, hβ, hp, hs⟩ := ht
    obtain ⟨W', s'⟩ := t'
    cases s' <;> first | exact hs.elim | skip
    have hp : W' = .act (.group (.fut (β.f φ)) q (es.map (Actual.ren ρ β))) (Q.ren ρ β) := hp
    subst hp
    cases h₂ with
    | «local» hi'' _ hl' => rw [hi'] at hi''; cases hi''; rw [hl'.form.1] at f₄'; cases f₄'
    | done hi'' | par hi'' | spawn hi'' => rw [hi'] at hi''; cases hi''
    | error | caught => cases hk
    | wakeDoomed _ _ hd | kill _ _ hd => exact (hnd' hd).elim
    | @group _ j' g' _ _ _ _ hi'' _ hj' hg' =>
      rw [hi'] at hi''; cases hi''
      have eφ : β.f φ = d.ν.f φ := hβ φ (by simp [Proc.fn, Action.names, Cap.names])
      obtain ⟨π, a₁, b₁⟩ := Ren.set_one d.π j j'
      obtain ⟨γ, a₂, b₂⟩ := Ren.set_one d.γ g g'
      have old : ∀ n, S.T n ≠ none → π.f n = d.π.f n := fun n hn => b₁ n (fun e => hn (e ▸ hj)) (fun e => by
        obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hn
        obtain ⟨_, ht', _⟩ := H.iso.T_some ht
        rw [e, hj'] at ht'; cases ht')
      have oldg : ∀ n, S.G n ≠ none → γ.f n = d.γ.f n := fun n hn => b₂ n (fun e => hn (e ▸ hg)) (fun e => by
        obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hn
        have ht' := H.iso.G_some ht
        rw [e, hg'] at ht'; cases ht')
      have ei := old i (some_ne hi)
      have h' := H.iso.changeIds H.left.grpOfTask H.left.parent old oldg
      have gi := h'.grp i (some_ne hi)
      have s₁ : Task.Same d.ν ⟨Q, .run⟩ ⟨Q.ren ρ β, .run⟩ := (Proc.Same.rest hβ (fun n hn => by simp [Proc.fn, hn])).task
      have s₂ : Task.Same d.ν ⟨.act (.call q es) .nil, .run⟩ ⟨.act (.call q (es.map (Actual.ren ρ β))) .nil, .run⟩ :=
        ⟨ρ, β, fun n hn => hβ n (by simp [Proc.fn, Action.names] at hn ⊢; exact .inr (.inl hn)), rfl, trivial⟩
      refine ⟨rfl, _, h'.ext, h'.Φ, h'.M, ?_, fun n => ?_, fun n hn => ?_⟩
      · rw [← a₁, ← ei]
        exact setAt_rel (π := π) (setAt_rel (π := π) h'.T i (.some s₁)) j (.some s₂)
      · show setAt S'.G g' (some ⟨S'.grp (d.π.f i), β.f φ, none⟩) (γ.f n) = (setAt S.G g (some ⟨S.grp i, φ, none⟩) n).map (GEntry.ren γ d.ν)
        have := setAt_mates (ν := γ) (r := GEntry.ren γ d.ν) h'.G g (some ⟨S.grp i, φ, none⟩) n
        rw [a₂] at this
        rw [← this, eφ]
        have gi' : S'.grp (d.π.f i) = (S.grp i).map γ.f := by rw [← ei]; exact gi
        rw [gi']; rfl
      · show setAt S'.grp j' (some g') (π.f n) = (setAt S.grp j (some g) n).map γ.f
        by_cases e₂ : n = j
        · subst e₂; rw [a₁, setAt_same, setAt_same, ← a₂]; rfl
        · have e₂' : π.f n ≠ j' := fun e => e₂ (π.f_inj (e.trans a₁.symm))
          rw [setAt_other _ _ e₂, setAt_other _ _ e₂']
          have hn : setAt (setAt S.T i (some ⟨Q, .run⟩)) j (some ⟨.act (.call q es) .nil, .run⟩) n ≠ none := hn
          rw [setAt_other _ _ e₂] at hn
          exact h'.grp n (tasks hi rfl n hn)
  | @error _ t e hi hnd hr hg =>
    obtain ⟨t', hi', ht⟩ := H.iso.T_some hi
    have hnd' : ¬ Doomed S' (d.π.f i) := fun hn => hnd ((H.iso.doomed_iff hi).mp hn)
    have gi := H.iso.grp i (some_ne hi)
    rw [hg] at gi
    cases h₂ with
    | «local» _ _ hl' => rw [hl'.form.2] at hk; cases hk
    | done | par | spawn | group => cases hk
    | wakeDoomed _ _ hd | kill _ _ hd => exact (hnd' hd).elim
    | caught _ _ _ hg' => rw [gi] at hg'; cases hg'
    | error hi'' _ hr' _ =>
      rw [hi'] at hi''; cases hi''
      cases errk hi hi' hr hr'
      exact ⟨rfl, d, H.iso.ext, H.poison hi hi' ht e, H.iso.markM ht e, setAt_rel H.iso.T i .none, H.iso.G,
        fun n hn => H.iso.grp n (tasks' n hn)⟩
  | @caught _ t e g hi hnd hr hg =>
    obtain ⟨t', hi', ht⟩ := H.iso.T_some hi
    have hnd' : ¬ Doomed S' (d.π.f i) := fun hn => hnd ((H.iso.doomed_iff hi).mp hn)
    have gi := H.iso.grp i (some_ne hi)
    rw [hg] at gi
    cases h₂ with
    | «local» _ _ hl' => rw [hl'.form.2] at hk; cases hk
    | done | par | spawn | group => cases hk
    | wakeDoomed _ _ hd | kill _ _ hd => exact (hnd' hd).elim
    | error _ _ _ hg' => rw [gi] at hg'; cases hg'
    | caught hi'' _ hr' hg' =>
      rw [hi'] at hi''; cases hi''
      rw [gi] at hg'; cases hg'
      cases errk hi hi' hr hr'
      exact ⟨rfl, d, H.iso.ext, H.poison hi hi' ht e, H.iso.markM ht e, setAt_rel H.iso.T i .none, H.iso.markG g e,
        fun n hn => H.iso.grp n (tasks' n hn)⟩
  | @wakeDoomed _ Q s hi hs hd =>
    obtain ⟨t', hi', ht⟩ := H.iso.T_some hi
    have hd' := H.iso.doomed hi hd
    cases h₂ with
    | «local» _ hnd | done _ hnd | par _ hnd | spawn _ hnd | group _ hnd | error _ hnd | caught _ hnd => exact (hnd hd').elim
    | kill hi'' hs' =>
      rw [hi'] at hi''; cases hi''
      obtain ⟨_, _, _, _, hst⟩ := ht
      exfalso
      rcases hs with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases hs' with rfl | ⟨_, _, rfl⟩ <;> exact hst.elim
    | wakeDoomed hi'' _ _ =>
      rw [hi'] at hi''; cases hi''
      obtain ⟨ρ, β, hβ, hp, _⟩ := ht
      exact ⟨rfl, d, H.iso.ext, H.iso.Φ, H.iso.M, setAt_rel H.iso.T i (.some ⟨ρ, β, hβ, hp, trivial⟩), H.iso.G,
        fun n hn => H.iso.grp n (tasks hi rfl n hn)⟩
  | @kill _ Q s hi hs hd =>
    obtain ⟨t', hi', ht⟩ := H.iso.T_some hi
    have hd' := H.iso.doomed hi hd
    cases h₂ with
    | «local» _ hnd | done _ hnd | par _ hnd | spawn _ hnd | group _ hnd | error _ hnd | caught _ hnd => exact (hnd hd').elim
    | wakeDoomed hi'' hs' =>
      rw [hi'] at hi''; cases hi''
      obtain ⟨_, _, _, _, hst⟩ := ht
      exfalso
      rcases hs with rfl | ⟨_, _, rfl⟩ <;> rcases hs' with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hst.elim
    | kill hi'' _ _ =>
      rw [hi'] at hi''; cases hi''
      exact ⟨rfl, d, H.iso.ext, H.poison hi hi' ht .aborted, H.iso.markM ht .aborted, setAt_rel H.iso.T i .none, H.iso.G,
        fun n hn => H.iso.grp n (tasks' n hn)⟩

end Local

/-! ### Ends stay apart -/

section Ends

variable {P : Program} {S S' : State13}

/-- Mailboxes with the same ends, in both states. -/
theorem EndsApart.of_same (h : S.EndsApart) (hM : ∀ c mb', S'.M c = some mb' → ∃ mb, S.M c = some mb ∧ mb'.ends = mb.ends) : S'.EndsApart := by
  intro c₁ c₂ mb₁ mb₂ n h₁ h₂ e₁ e₂
  obtain ⟨m₁, a₁, b₁⟩ := hM c₁ mb₁ h₁
  obtain ⟨m₂, a₂, b₂⟩ := hM c₂ mb₂ h₂
  unfold MBox.HasEnd at e₁ e₂
  rw [b₁] at e₁; rw [b₂] at e₂
  exact h c₁ c₂ m₁ m₂ n a₁ a₂ e₁ e₂

theorem setAt_ends {M : Name → Option MBox} {c : Name} {mb mb₁ : MBox} (hc : M c = some mb) (he : mb₁.ends = mb.ends) :
    ∀ c' mb', setAt M c (some mb₁) c' = some mb' → ∃ mb, M c' = some mb ∧ mb'.ends = mb.ends := by
  intro c' mb' h
  by_cases e : c' = c
  · subst e; rw [setAt_same] at h; cases h; exact ⟨mb, hc, he⟩
  · rw [setAt_other _ _ e] at h; exact ⟨mb', h, rfl⟩

theorem lstep_ends {o : Name → Prop} {t t' : Task} {ℓ : Label13} {Φ' : FStore} {M' : Name → Option MBox} (h : LStep13 P S o t ℓ Φ' M' t')
    (hS : S.EndsApart) : ({ S with M := M' } : State13).EndsApart := by
  have same : ({ S with M := S.M } : State13).EndsApart := hS
  cases h with
  | newc hc _ =>
    intro c₁ c₂ mb₁ mb₂ n h₁ h₂ e₁ e₂
    have key : ∀ {c' : Name} {mb : MBox} {k : Name} {κ : Nat}, setAt S.M k (some ⟨[], κ, none, none⟩) c' = some mb → mb.HasEnd n →
        S.M c' = some mb := by
      intro c' mb k κ h e
      by_cases h' : c' = k
      · subst h'; rw [setAt_same] at h; cases h; obtain ⟨_, _, e, _⟩ := e; cases e
      · rwa [setAt_other _ _ h'] at h
    exact hS c₁ c₂ mb₁ mb₂ n (key h₁ e₁) (key h₂ e₂) e₁ e₂
  | @newce c cp cm τ κ Q hc hcp hcm _ _ _ _ _ _ =>
    intro c₁ c₂ mb₁ mb₂ n h₁ h₂ e₁ e₂
    have key : ∀ {c' : Name} {mb : MBox}, setAt S.M c (some ⟨[], κ, none, some (cp, cm)⟩) c' = some mb → mb.HasEnd n →
        (c' = c ∧ (n = cp ∨ n = cm)) ∨ (c' ≠ c ∧ S.M c' = some mb) := by
      intro c' mb h e
      by_cases h' : c' = c
      · subst h'; rw [setAt_same] at h; cases h
        obtain ⟨_, _, e, hn⟩ := e; cases e; exact .inl ⟨rfl, hn⟩
      · rw [setAt_other _ _ h'] at h; exact .inr ⟨h', h⟩
    have no : ∀ {c' : Name} {mb : MBox}, S.M c' = some mb → mb.HasEnd n → (n = cp ∨ n = cm) → False := by
      intro c' mb h e hn
      rcases hn with rfl | rfl
      · exact hcp.2.2.1 ⟨c', mb, h, e⟩
      · exact hcm.2.2.1 ⟨c', mb, h, e⟩
    rcases key h₁ e₁ with ⟨rfl, n₁⟩ | ⟨_, k₁⟩ <;> rcases key h₂ e₂ with ⟨rfl, n₂⟩ | ⟨_, k₂⟩
    · rfl
    · exact (no k₂ e₂ n₁).elim
    · exact (no k₁ e₁ n₂).elim
    · exact hS c₁ c₂ mb₁ mb₂ n k₁ k₂ e₁ e₂
  | send _ hc | recv _ hc | onRecv hc => exact EndsApart.of_same hS (setAt_ends hc rfl)
  | _ => exact same

theorem rule_ends {ℓ : Label13} {i : Ident} (h : Rule13 P S ℓ i S') (hS : S.EndsApart) : S'.EndsApart := by
  have mark : ∀ {Q : Proc} {e : Err} {c : Name} {mb' : MBox}, markM S.M Q e c = some mb' → ∃ mb, S.M c = some mb ∧ mb'.ends = mb.ends := by
    intro Q e c mb' h
    unfold markM at h
    obtain ⟨mb, h₁, h₂⟩ := Option.map_eq_some_iff.mp h
    refine ⟨mb, h₁, ?_⟩
    rw [← h₂]; split <;> rfl
  cases h with
  | «local» _ _ hl => exact lstep_ends hl hS
  | error | caught | kill => exact EndsApart.of_same hS (fun c mb' h => mark h)
  | _ => exact EndsApart.of_same hS (fun c mb' h => ⟨mb', h, rfl⟩)

theorem settle_ends (hS : S.EndsApart) : (settle S).EndsApart := by
  refine EndsApart.of_same hS (fun c mb' h => ?_)
  have h : (S.M c).map _ = some mb' := h
  obtain ⟨mb, h₁, h₂⟩ := Option.map_eq_some_iff.mp h
  refine ⟨mb, h₁, ?_⟩
  rw [← h₂]; split <;> rfl

theorem initial_ends (P₀ : Proc) (i₀ : Ident) : (State13.initial P₀ i₀).EndsApart := by
  intro c₁ _ mb₁ _ _ h₁; cases h₁

theorem tstep_ends {ℓ : Label13} {i : Ident} (h : TStep13 P S ℓ i S') (hS : S.EndsApart) : S'.EndsApart := by
  obtain ⟨U, hr, rfl⟩ := h
  exact settle_ends (rule_ends hr hS)

end Ends

/-! ### Steps -/

/-- **A task has only one step up to names** (§3.1, §3.3): in two well-typed states that are the same up to renaming, the steps of corresponding tasks
have the same label, and lead to states that are the same up to renaming. -/
theorem Twins'.step {P : Program} {Δ Δ' : NCtx} {S S' : State13} {Pis Pis' : Ident → PCtx} {d : Maps} (H : Twins' P Δ Δ' S S' Pis Pis' d)
    {cls : Sym → List (List Var × Goal)} (hF : P.Fixed cls) {i : Ident} {ℓ ℓ' : Label13} {U U' : State13}
    (hq : ∀ i t, S.T i = some t → t.Tame P.D) (h₁ : TStep13 P S ℓ i U)
    (h₂ : TStep13 P S' ℓ' (d.π.f i) U') (hk : ℓ.isErr = ℓ'.isErr) (hin : ∀ c v, ℓ ≠ .inp c v) (hin' : ∀ c v, ℓ' ≠ .inp c v) :
    ℓ' = ℓ ∧ ∃ d' : Maps, Iso P.D d' U U' := by
  obtain ⟨V, hr, rfl⟩ := h₁
  obtain ⟨V', hr', rfl⟩ := h₂
  obtain ⟨e, d', h⟩ := H.rule hF hq hr hr' hk hin hin'
  obtain ⟨_, _, _, hw⟩ := rule13_preserves H.ok H.left hr
  exact ⟨e, d', h.settle hw.capsApart⟩

end StreamLog
