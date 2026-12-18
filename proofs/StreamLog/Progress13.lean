/-
StreamLog v0.13.2, §4.3: Theorem 2 (progress) for the states of v0.13.

If `Δ ⊢ S` and a task is in status `run` or `srch`, it has a step with a program label
(`theorem2_13`). A doomed task has R-KILL. Otherwise, as for v0.12, by cases on the head of
its process or on its search status, with the cases §4.3 adds for v0.13: a send on `c` or
`c⁺` has R-SEND, R-SEND-BLK or R-SEND-GONE; a receive on `c` or `c⁻` has R-RECV,
R-RECV-EMPTY or R-RECV-END; `on` has R-ON-RECV, R-ON-EMPTY, R-ON-END or R-ON-ERR; `group`
has R-GROUP; a failure is R-ERROR with `err(e)` outside a group and `caught(e)` in one.

The hypotheses are those of v0.12 (`VariantsExist`, `ProcVariantsExist`, `SetValuesExist`,
`BulkSetsExist`, `ExtInhabited`, binders apart). `ExtInhabited` also says that an external
channel carries no promises: a value never has a message type, so the payload type of an
`Ext` channel is not one, and a send or receive on it has no capabilities.
-/
import StreamLog.NamesOk13
import StreamLog.Theorem2

namespace StreamLog

/-! ### Hypotheses and helpers -/

/-- The `ν`-binders of distinct tasks are distinct (v0.13). -/
def State13.BindersApart (S : State13) : Prop :=
  ∀ i j ti tj, i ≠ j → S.T i = some ti → S.T j = some tj → ∀ c, c ∈ ti.proc.bn → c ∉ tj.proc.bn

theorem lemma9_snd {D : Decls} {Δ : NCtx} {v : Term} {τ : Ty}
    (h : HasTy D Δ Ctx.empty v (.snd τ)) : ∃ c, v = .name c ∧ Δ c = some (.snd τ) := by
  cases h with
  | var h => rw [Ctx.empty_apply] at h; cases h
  | const h =>
    rcases D.constTy_cases h with ⟨b, hb⟩ | ⟨d, args, hd⟩
    · cases hb
    · cases hd
  | sndEnd h => exact ⟨_, rfl, h⟩

theorem lemma9_rcv {D : Decls} {Δ : NCtx} {v : Term} {τ : Ty}
    (h : HasTy D Δ Ctx.empty v (.rcv τ)) : ∃ c, v = .name c ∧ Δ c = some (.rcv τ) := by
  cases h with
  | var h => rw [Ctx.empty_apply] at h; cases h
  | const h =>
    rcases D.constTy_cases h with ⟨b, hb⟩ | ⟨d, args, hd⟩
    · cases hb
    · cases hd
  | rcvEnd h => exact ⟨_, rfl, h⟩

theorem Reach.occurs {S : State13} {n : Name} (h : Reach S n) : Occurs S n := by
  cases h with
  | proc hi hn => exact .proc hi hn
  | fut _ hΦ hn => exact .fut hΦ hn
  | msgC _ hM hm hn => exact .msg hM hm hn
  | msgM _ hM _ hm hn => exact .msg hM hm hn

theorem PlainlyAbandoned.abandoned {S : State13} {c : Name} (h : PlainlyAbandoned S c) :
    Abandoned S c := by
  obtain ⟨mb, hM, hc, hcm⟩ := h
  exact ⟨mb, hM, fun hr => hc hr.occurs, fun cp cm he hr => hcm cp cm he hr.occurs⟩

theorem fresh_ident13 {S : State13} (h : ∃ l : List Ident, ∀ i, S.T i ≠ none → i ∈ l)
    (extra : List Ident) : ∃ j, S.T j = none ∧ j ∉ extra := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨j, hj⟩ := exists_fresh (l ++ extra)
  refine ⟨j, ?_, fun h => hj (List.mem_append_right _ h)⟩
  apply Classical.byContradiction
  intro hne
  exact hj (List.mem_append_left _ (hl j hne))

theorem fresh_group {S : State13} (h : ∃ l : List GName, ∀ g, S.G g ≠ none → g ∈ l) :
    ∃ g, S.G g = none := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨g, hg⟩ := exists_fresh l
  exact ⟨g, Classical.byContradiction fun hne => hg (hl g hne)⟩

theorem caps_futs {Pi : PCtx} (hpv : ∀ y, Pi (.pvar y) = none) :
    ∀ {ws : List Cap} {σs : List Ty}, ws.length = σs.length →
      (∀ w σ, (w, σ) ∈ ws.zip σs → Pi w = some σ) → ∃ φs : List Name, ws = φs.map Cap.fut
  | [], _, _, _ => ⟨[], rfl⟩
  | w :: ws, σ :: σs, hl, h => by
    obtain ⟨φs, hφs⟩ := caps_futs hpv (Nat.succ.inj hl)
      (fun w' σ' hz => h w' σ' (List.mem_cons_of_mem _ hz))
    cases w with
    | fut φ => exact ⟨φ :: φs, by rw [hφs]; rfl⟩
    | pvar y =>
      have := h (.pvar y) σ List.mem_cons_self
      rw [hpv y] at this; cases this
  | _ :: _, [], hl, _ => by simp at hl

theorem msgOf_nil_of_notMsg {τ : Ty} {σs : List Ty} (h : (τ.msgOf σs).NotMsg) : σs = [] := by
  cases σs with
  | nil => rfl
  | cons σ σs => exact absurd rfl (h τ (σ :: σs))

section Positions

variable {P : Program} {Δ : NCtx} {S : State13} {Pis : Ident → PCtx}

/-- A name outside `dom Δ` is unallocated. -/
theorem WTW13U.unalloc_of_dom (h : WTW13U P Δ S Pis) {c : Name} (hc : Δ c = none) :
    Unalloc13 P S c := by
  have h' : ¬ (S.Φ c ≠ none ∨ S.M c ≠ none ∨ S.IsEnd c ∨ P.D.ext c ≠ none) :=
    fun h' => (h.dom c).2 h' hc
  exact ⟨Classical.byContradiction fun hn => h' (Or.inl hn),
    Classical.byContradiction fun hn => h' (Or.inr (Or.inl hn)),
    fun hn => h' (Or.inr (Or.inr (Or.inl hn))),
    Classical.byContradiction fun hn => h' (Or.inr (Or.inr (Or.inr hn)))⟩

/-- The ends of the mailbox of `c`, as a list. -/
def endsOf (S : State13) (c : Name) : List Name :=
  match S.M c with
  | some mb => match mb.ends with
    | some (cp, cm) => [cp, cm]
    | none => []
  | none => []

/-- The allocated names are finitely many. -/
theorem WTW13U.unalloc_of_fresh (hP : P.Ok) (h : WTW13U P Δ S Pis) :
    ∃ l : List Name, ∀ c, c ∉ l → Unalloc13 P S c := by
  obtain ⟨l₁, h₁⟩ := h.finΦ
  obtain ⟨l₂, h₂⟩ := h.finM
  obtain ⟨l₃, h₃⟩ := hP.extFin
  refine ⟨l₁ ++ l₂ ++ l₂.flatMap (endsOf S) ++ l₃, fun c hc => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact Classical.byContradiction fun h' => hc (by simp [h₁ c h'])
  · exact Classical.byContradiction fun h' => hc (by simp [h₂ c h'])
  · rintro ⟨c', mb, hM, cp, cm, he, hn⟩
    apply hc
    have hc' : c' ∈ l₂ := h₂ c' (by rw [hM]; exact Option.some_ne_none _)
    have : c ∈ endsOf S c' := by
      simp only [endsOf, hM, he]
      rcases hn with rfl | rfl <;> simp
    simp only [List.mem_append, List.mem_flatMap]
    exact Or.inl (Or.inr ⟨c', hc', this⟩)
  · exact Classical.byContradiction fun h' => hc (by simp [h₃ c h'])

/-- The name of a channel typed `ch(μ)` is a mailbox or an `Ext` channel; one typed
`snd(μ)` is the send end of a mailbox. -/
theorem WTW13U.send_pos (hP : P.Ok) (h : WTW13U P Δ S Pis) {Γ : Ctx} (hU : Γ.AllU) {k : Term} {μ : Ty}
    (hk : HasTy P.D Δ Γ k (.ch μ) ∨ HasTy P.D Δ Γ k (.snd μ)) (hg : Γ.gr k) :
    ∃ k', k = .name k' ∧
      ((∃ c mb, S.M c = some mb ∧ mb.SendPos c k') ∨
        (Δ k' = some (.ch μ) ∧ P.D.ext k' ≠ none)) := by
  have hk0 := hU.gr_closed hg
  rcases hk with hk | hk
  · obtain ⟨c, rfl, hΔ⟩ := lemma9_ch (hk.to_empty hk0)
    refine ⟨c, rfl, ?_⟩
    rcases (h.dom c).1 (by rw [hΔ]; exact Option.some_ne_none _) with hΦ | hM | hE | hX
    · exfalso
      cases hf : S.Φ c with
      | none => exact hΦ hf
      | some f =>
        obtain ⟨τ', hΔ', _⟩ := h.store c f hf
        rw [hΔ] at hΔ'; cases hΔ'
    · cases hm : S.M c with
      | none => exact absurd hm hM
      | some mb => exact Or.inl ⟨c, mb, hm, Or.inl rfl⟩
    · exfalso
      obtain ⟨c', mb, hm, cp, cm, he, hn⟩ := hE
      obtain ⟨_, _, _, _, hends, _⟩ := h.mbox c' mb hm
      obtain ⟨h₁, h₂⟩ := hends cp cm he
      rcases hn with rfl | rfl
      · rw [hΔ] at h₁; cases h₁
      · rw [hΔ] at h₂; cases h₂
    · exact Or.inr ⟨hΔ, hX⟩
  · obtain ⟨c, rfl, hΔ⟩ := lemma9_snd (hk.to_empty hk0)
    refine ⟨c, rfl, Or.inl ?_⟩
    rcases (h.dom c).1 (by rw [hΔ]; exact Option.some_ne_none _) with hΦ | hM | hE | hX
    · exfalso
      cases hf : S.Φ c with
      | none => exact hΦ hf
      | some f =>
        obtain ⟨τ', hΔ', _⟩ := h.store c f hf
        rw [hΔ] at hΔ'; cases hΔ'
    · exfalso
      cases hm : S.M c with
      | none => exact hM hm
      | some mb =>
        obtain ⟨_, _, hΔ', _⟩ := h.mbox c mb hm
        rw [hΔ] at hΔ'; cases hΔ'
    · obtain ⟨c', mb, hm, cp, cm, he, hn⟩ := hE
      obtain ⟨_, _, _, _, hends, _⟩ := h.mbox c' mb hm
      obtain ⟨_, h₂⟩ := hends cp cm he
      rcases hn with rfl | rfl
      · exact ⟨c', mb, hm, Or.inr ⟨cm, he⟩⟩
      · rw [hΔ] at h₂; cases h₂
    · exfalso
      cases hx : P.D.ext c with
      | none => exact hX hx
      | some σ =>
        obtain ⟨τ', rfl⟩ := hP.extCh c σ hx
        have := h.agree c _ hx
        rw [hΔ] at this; cases this

/-- The name of a channel typed `ch(μ)` is a mailbox or an `Ext` channel; one typed
`rcv(μ)` is the receive end of a mailbox. -/
theorem WTW13U.recv_pos (hP : P.Ok) (h : WTW13U P Δ S Pis) {Γ : Ctx} (hU : Γ.AllU) {k : Term} {μ : Ty}
    (hk : HasTy P.D Δ Γ k (.ch μ) ∨ HasTy P.D Δ Γ k (.rcv μ)) (hg : Γ.gr k) :
    ∃ k', k = .name k' ∧
      ((∃ c mb, S.M c = some mb ∧ mb.RecvPos c k') ∨
        (Δ k' = some (.ch μ) ∧ P.D.ext k' ≠ none)) := by
  have hk0 := hU.gr_closed hg
  rcases hk with hk | hk
  · obtain ⟨c, rfl, hΔ⟩ := lemma9_ch (hk.to_empty hk0)
    refine ⟨c, rfl, ?_⟩
    rcases (h.dom c).1 (by rw [hΔ]; exact Option.some_ne_none _) with hΦ | hM | hE | hX
    · exfalso
      cases hf : S.Φ c with
      | none => exact hΦ hf
      | some f =>
        obtain ⟨τ', hΔ', _⟩ := h.store c f hf
        rw [hΔ] at hΔ'; cases hΔ'
    · cases hm : S.M c with
      | none => exact absurd hm hM
      | some mb => exact Or.inl ⟨c, mb, hm, Or.inl rfl⟩
    · exfalso
      obtain ⟨c', mb, hm, cp, cm, he, hn⟩ := hE
      obtain ⟨_, _, _, _, hends, _⟩ := h.mbox c' mb hm
      obtain ⟨h₁, h₂⟩ := hends cp cm he
      rcases hn with rfl | rfl
      · rw [hΔ] at h₁; cases h₁
      · rw [hΔ] at h₂; cases h₂
    · exact Or.inr ⟨hΔ, hX⟩
  · obtain ⟨c, rfl, hΔ⟩ := lemma9_rcv (hk.to_empty hk0)
    refine ⟨c, rfl, Or.inl ?_⟩
    rcases (h.dom c).1 (by rw [hΔ]; exact Option.some_ne_none _) with hΦ | hM | hE | hX
    · exfalso
      cases hf : S.Φ c with
      | none => exact hΦ hf
      | some f =>
        obtain ⟨τ', hΔ', _⟩ := h.store c f hf
        rw [hΔ] at hΔ'; cases hΔ'
    · exfalso
      cases hm : S.M c with
      | none => exact hM hm
      | some mb =>
        obtain ⟨_, _, hΔ', _⟩ := h.mbox c mb hm
        rw [hΔ] at hΔ'; cases hΔ'
    · obtain ⟨c', mb, hm, cp, cm, he, hn⟩ := hE
      obtain ⟨_, _, _, _, hends, _⟩ := h.mbox c' mb hm
      obtain ⟨h₁, _⟩ := hends cp cm he
      rcases hn with rfl | rfl
      · rw [hΔ] at h₁; cases h₁
      · exact ⟨c', mb, hm, Or.inr ⟨cp, he⟩⟩
    · exfalso
      cases hx : P.D.ext c with
      | none => exact hX hx
      | some σ =>
        obtain ⟨τ', rfl⟩ := hP.extCh c σ hx
        have := h.agree c _ hx
        rw [hΔ] at this; cases this

/-- A future position is an allocated future. -/
theorem WTW13U.fut_pos (hP : P.Ok) (h : WTW13U P Δ S Pis) {Γ : Ctx} (hU : Γ.AllU) {k : Term}
    {τ : Ty} (hk : HasTy P.D Δ Γ k (.fut τ)) (hg : Γ.gr k) :
    ∃ φ f, k = .name φ ∧ S.Φ φ = some f := by
  obtain ⟨φ, rfl, hΔ⟩ := lemma9_fut (hk.to_empty (hU.gr_closed hg))
  rcases (h.dom φ).1 (by rw [hΔ]; exact Option.some_ne_none _) with hΦ | hM | hE | hX
  · cases hf : S.Φ φ with
    | none => exact absurd hf hΦ
    | some f => exact ⟨φ, f, rfl, hf⟩
  · exfalso
    cases hm : S.M φ with
    | none => exact hM hm
    | some mb =>
      obtain ⟨_, _, hΔ', _⟩ := h.mbox φ mb hm
      rw [hΔ] at hΔ'; cases hΔ'
  · exfalso
    obtain ⟨c', mb, hm, cp, cm, he, hn⟩ := hE
    obtain ⟨_, _, _, _, hends, _⟩ := h.mbox c' mb hm
    obtain ⟨h₁, h₂⟩ := hends cp cm he
    rcases hn with rfl | rfl
    · rw [hΔ] at h₁; cases h₁
    · rw [hΔ] at h₂; cases h₂
  · exfalso
    cases hx : P.D.ext φ with
    | none => exact hX hx
    | some σ =>
      obtain ⟨τ', rfl⟩ := hP.extCh φ σ hx
      have := h.agree φ _ hx
      rw [hΔ] at this; cases this

/-- An `Ext` channel's payload type is not a message type (`ExtInhabited`). -/
theorem ext_no_promises (hinh : ExtInhabited P) (h : WTW13U P Δ S Pis) {c : Name} {μ : Ty}
    (hΔ : Δ c = some (.ch μ)) (hX : P.D.ext c ≠ none) :
    P.D.ext c = some (.ch μ) ∧ μ.NotMsg := by
  cases hx : P.D.ext c with
  | none => exact absurd hx hX
  | some σ =>
    have e := h.agree c σ hx
    rw [hΔ] at e; cases e
    obtain ⟨v, hv⟩ := hinh c μ hx
    exact ⟨rfl, hv.notMsg_empty⟩

end Positions

end StreamLog

namespace StreamLog

section Ground

variable {D : Decls} {O : VSet} {Δ : NCtx} {Γ : Ctx} {Pi : PCtx}

theorem Typed.sendView_gr {Q₀ Q : Proc} {k t : Term} {ws : List Cap}
    (h : Typed D O Γ Δ Pi Q₀) (hv : Q₀.sendView = some (k, t, ws, Q)) : Γ.gr k ∧ Γ.gr t := by
  cases Q₀ with
  | act a Q' =>
    cases a with
    | send k' t' =>
      simp only [Proc.sendView, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hv
      cases h with | send _ hgk _ hgt _ => exact ⟨hgk, hgt⟩
    | sendc k' t' ws' =>
      simp only [Proc.sendView, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hv
      cases h with | sendc _ hgk _ hgt _ _ _ _ => exact ⟨hgk, hgt⟩
    | _ => simp [Proc.sendView] at hv
  | _ => simp [Proc.sendView] at hv

theorem Typed.recvView_gr {Q₀ Q : Proc} {k : Term} {x : Var} {ys : List Var}
    (h : Typed D O Γ Δ Pi Q₀) (hv : Q₀.recvView = some (k, x, ys, Q)) : Γ.gr k := by
  cases Q₀ with
  | act a Q' =>
    cases a with
    | recv k' x' =>
      simp only [Proc.recvView, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hv
      cases h with | recv _ hgk _ _ _ _ => exact hgk
    | _ => simp [Proc.recvView] at hv
  | recvc k' x' ys' Q' =>
    simp only [Proc.recvView, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hv
    cases h with | recvc _ hgk _ _ _ _ _ _ _ => exact hgk
  | _ => simp [Proc.recvView] at hv

theorem Typed.on_gr {k : Term} {x : Var} {ys : List Var} {Q₁ Q₂ : Proc}
    (h : Typed D O Γ Δ Pi (.on k x ys Q₁ Q₂)) : Γ.gr k := by
  cases h with | on _ hgk _ _ _ _ _ _ _ _ => exact hgk

end Ground

theorem MBox.SendPos.base {mb : MBox} {c k : Name} (h : mb.SendPos c k) : mb.Base c k := by
  rcases h with rfl | ⟨cm, he⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨k, cm, he, Or.inl rfl⟩

theorem MBox.RecvPos.base {mb : MBox} {c k : Name} (h : mb.RecvPos c k) : mb.Base c k := by
  rcases h with rfl | ⟨cp, he⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨cp, k, he, Or.inr rfl⟩

end StreamLog

namespace StreamLog

/-! ### Progress -/

section Progress

variable {P : Program} {Δ : NCtx} {S : State13} {Pis : Ident → PCtx}

/-- A failure is a step: R-ERROR with `err(e)` outside a group, `caught(e)` in one. -/
theorem raise13 {i : Ident} {t : Task} {e : Err} (hi : S.T i = some t) (hnd : ¬ Doomed S i)
    (hr : Raises13 P S t e) : ∃ ℓ S'', Rule13 P S ℓ i S'' := by
  cases hg : S.grp i with
  | none => exact ⟨_, _, Rule13.error hi hnd hr hg⟩
  | some g => exact ⟨_, _, Rule13.caught hi hnd hr hg⟩

/-- A send (`k⟨t⟩` or `k⟨t ; w̄⟩`) has R-SEND, R-SEND-BLK, R-SEND-GONE or R-OUT. -/
theorem progress_send (hP : P.Ok) (hinh : ExtInhabited P) (h : WTW13U P Δ S Pis) {i : Ident}
    {Q₀ Q : Proc} {k t : Term} {ws : List Cap} (hi : S.T i = some ⟨Q₀, .run⟩)
    (hnd : ¬ Doomed S i) {Γ : Ctx} (hU : Γ.AllU) (hty : Typed P.D VSet.empty Γ Δ (Pis i) Q₀)
    (hview : Q₀.sendView = some (k, t, ws, Q)) : ∃ ℓ S'', Rule13 P S ℓ i S'' := by
  obtain ⟨τ, σs, hk, _, _, hlen, hcaps, _⟩ := hty.sendView_inv hview
  obtain ⟨hgk, hgt⟩ := hty.sendView_gr hview
  have ht0 : t.vars = [] := hU.gr_closed hgt
  obtain ⟨k', rfl, hpos⟩ := h.send_pos hP hU hk hgk
  rcases hpos with ⟨c, mb, hM, hsp⟩ | ⟨hΔ, hX⟩
  · by_cases hab : Abandoned S c
    · exact raise13 hi hnd (Raises13.sendGone hview hM hsp.base hab)
    · obtain ⟨_, _, _, hle, _, _⟩ := h.mbox c mb hM
      rcases Nat.lt_or_eq_of_le hle with hlt | heq
      · obtain ⟨φs, rfl⟩ := caps_futs (h.pvar i) hlen hcaps
        exact ⟨_, _, Rule13.local hi hnd
          (LStep13.send hview hM hsp hlt (fun hpl => hab hpl.abandoned) ht0 rfl)⟩
      · exact ⟨_, _, Rule13.local hi hnd (LStep13.sendBlk hview hM hsp.base heq hab)⟩
  · obtain ⟨_, hτm⟩ := ext_no_promises hinh h hΔ hX
    have hσ := msgOf_nil_of_notMsg hτm
    subst hσ
    have hws : ws = [] := List.eq_nil_of_length_eq_zero hlen
    subst hws
    exact ⟨_, _, Rule13.local hi hnd (LStep13.out hview hX ht0)⟩

/-- A receive (`k(x)` or `k(x ; ȳ)`) has R-RECV, R-RECV-EMPTY, R-RECV-END or R-IN. -/
theorem progress_recv (hP : P.Ok) (hinh : ExtInhabited P) (h : WTW13U P Δ S Pis) {i : Ident}
    {Q₀ Q : Proc} {k : Term} {x : Var} {ys : List Var} (hi : S.T i = some ⟨Q₀, .run⟩)
    (hnd : ¬ Doomed S i) {Γ : Ctx} (hU : Γ.AllU) (hty : Typed P.D VSet.empty Γ Δ (Pis i) Q₀)
    (hview : Q₀.recvView = some (k, x, ys, Q)) : ∃ ℓ S'', Rule13 P S ℓ i S'' := by
  obtain ⟨τ, σs, hk, _, _, hlen, _⟩ := hty.recvView_inv hview
  have hgk := hty.recvView_gr hview
  obtain ⟨k', rfl, hpos⟩ := h.recv_pos hP hU hk hgk
  rcases hpos with ⟨c, mb, hM, hrp⟩ | ⟨hΔ, hX⟩
  · cases hq : mb.q with
    | cons m q => exact ⟨_, _, Rule13.local hi hnd (LStep13.recv hview hM hrp hq)⟩
    | nil =>
      by_cases hcl : Closed S c
      · cases hmk : mb.mark with
        | none => exact raise13 hi hnd (Raises13.recvEnd hview hM hrp.base hq hcl hmk)
        | some e => exact raise13 hi hnd (Raises13.recvEndErr hview hM hrp.base hq hcl hmk)
      · exact ⟨_, _, Rule13.local hi hnd (LStep13.recvEmpty hview hM hrp.base hq hcl)⟩
  · obtain ⟨hext, hτm⟩ := ext_no_promises hinh h hΔ hX
    have hσ := msgOf_nil_of_notMsg hτm
    subst hσ
    have hys : ys = [] := List.eq_nil_of_length_eq_zero hlen
    subst hys
    obtain ⟨v, hv⟩ := hinh k' _ hext
    exact ⟨_, _, Rule13.local hi hnd (LStep13.inp hview hext hv)⟩

/-- `on k(x ; ȳ) then … else …` has R-ON-RECV, R-ON-EMPTY, R-ON-END, R-ON-ERR or R-ON-IN. -/
theorem progress_on (hP : P.Ok) (hinh : ExtInhabited P) (h : WTW13U P Δ S Pis) {i : Ident}
    {k : Term} {x : Var} {ys : List Var} {Q₁ Q₂ : Proc}
    (hi : S.T i = some ⟨.on k x ys Q₁ Q₂, .run⟩) (hnd : ¬ Doomed S i) {Γ : Ctx} (hU : Γ.AllU)
    (hty : Typed P.D VSet.empty Γ Δ (Pis i) (.on k x ys Q₁ Q₂)) :
    ∃ ℓ S'', Rule13 P S ℓ i S'' := by
  obtain ⟨τ, σs, hk, _, _, hlen, _, _⟩ := hty.on_inv
  have hgk := hty.on_gr
  obtain ⟨k', rfl, hpos⟩ := h.recv_pos hP hU hk hgk
  rcases hpos with ⟨c, mb, hM, hrp⟩ | ⟨hΔ, hX⟩
  · cases hq : mb.q with
    | cons m q => exact ⟨_, _, Rule13.local hi hnd (LStep13.onRecv hM hrp hq)⟩
    | nil =>
      by_cases hcl : Closed S c
      · cases hmk : mb.mark with
        | none => exact ⟨_, _, Rule13.local hi hnd (LStep13.onEnd hM hrp.base hq hcl hmk)⟩
        | some e => exact raise13 hi hnd (Raises13.onErr hM hrp.base hq hcl hmk)
      · exact ⟨_, _, Rule13.local hi hnd (LStep13.onEmpty hM hrp.base hq hcl)⟩
  · obtain ⟨hext, hτm⟩ := ext_no_promises hinh h hΔ hX
    have hσ := msgOf_nil_of_notMsg hτm
    subst hσ
    have hys : ys = [] := List.eq_nil_of_length_eq_zero hlen
    subst hys
    obtain ⟨v, hv⟩ := hinh k' _ hext
    exact ⟨_, _, Rule13.local hi hnd (LStep13.onIn hext hv)⟩

end Progress

end StreamLog

namespace StreamLog

section Progress2

variable {P : Program} {Δ : NCtx} {S : State13} {Pis : Ident → PCtx}

/-- Theorem 2 of v0.13 for a task in status `run` that is not doomed, by cases on the head
of its process. -/
theorem progress_run13 (hP : P.Ok) (hpv : ProcVariantsExist P) (hbulk : BulkSetsExist P)
    (hinh : ExtInhabited P) (h : WTW13U P Δ S Pis) (hap : S.BindersApart) {i : Ident}
    {Q : Proc} (hi : S.T i = some ⟨Q, .run⟩) (hnd : ¬ Doomed S i) {Γ : Ctx} (hU : Γ.AllU)
    (hty : Typed P.D VSet.empty Γ Δ (Pis i) Q) : ∃ ℓ S'', Rule13 P S ℓ i S'' := by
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
          hpv q _ hsig (Proc.act (.call q es) Q').vars (l ++ Q'.bn)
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
        cases hty with
        | all _ _ _ _ _ hgpu _ =>
          have he := hgpu (by decide)
          cases p with
          | builtin b => simp [GpuEligible] at he
          | user r =>
            obtain ⟨s, hs⟩ := hbulk u r.sym ū
            by_cases hu : Unifiable [d] [s]
            · obtain ⟨θ, hθ⟩ := mguExists d s hu
              exact loc (LStep13.bulkAll (by decide) hs hθ)
            · exact raise13 hi hnd (Raises13.bulkFail (by decide) hs hu)
      | gpu =>
        cases hty with
        | all _ _ _ _ _ hgpu _ =>
          have he := hgpu (by decide)
          cases p with
          | builtin b => simp [GpuEligible] at he
          | user r =>
            obtain ⟨s, hs⟩ := hbulk u r.sym ū
            by_cases hu : Unifiable [d] [s]
            · obtain ⟨θ, hθ⟩ := mguExists d s hu
              exact loc (LStep13.bulkAll (by decide) hs hθ)
            · exact raise13 hi hnd (Raises13.bulkFail (by decide) hs hu)

/-- Theorem 2 of v0.13 for a searching task that is not doomed, as for v0.12. -/
theorem progress_srch13 (hP : P.Ok) (hvar : VariantsExist P) (hset : SetValuesExist P)
    {i : Ident} {Q : Proc} {Ξ : Stack} {A : List Term}
    (hi : S.T i = some ⟨Q, .srch Ξ A⟩) (hnd : ¬ Doomed S i) {Γ : Ctx} (hU : Γ.AllU)
    (hty : Typed P.D VSet.empty Γ Δ (Pis i) Q) (hinv : SearchInv P Q Ξ A) :
    ∃ ℓ S'', Rule13 P S ℓ i S'' := by
  have loc : ∀ {ℓ : Label13} {Φ' : FStore} {M' : Name → Option MBox} {t' : Task},
      LStep13 P S (Others13 S i) ⟨Q, .srch Ξ A⟩ ℓ Φ' M' t' → ∃ ℓ S'', Rule13 P S ℓ i S'' :=
    fun hl => ⟨_, _, Rule13.local hi hnd hl⟩
  obtain ⟨p, ū, ot, Y, hq, htrav, _⟩ := hinv
  have hr : Realized P.D Δ p ū := hq.realized hU hty
  obtain ⟨sig, _, hwm, _⟩ := lemma5_trav hP (mguTyped P.D) hr htrav
  cases Ξ with
  | nil =>
    cases hq with
    | once => exact raise13 hi hnd Raises13.onceNo
    | ite => exact loc LStep13.ifNo
    | @all d u _ _ Q' =>
      obtain ⟨s, hs⟩ := hset A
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

/-- A rule's label is a program label: `τ`, `c!v`, `c?v`, `err(e)` or `caught(e)`. -/
theorem Rule13.prog_label {ℓ : Label13} {i : Ident} {S'' : State13} (h : Rule13 P S ℓ i S'') :
    ℓ ≠ .ok ∧ ℓ ≠ .dead := by
  cases h with
  | «local» _ _ hl => cases hl <;> exact ⟨fun e => (nomatch e), fun e => (nomatch e)⟩
  | _ => exact ⟨fun e => (nomatch e), fun e => (nomatch e)⟩

/-- **Theorem 2 (progress), v0.13.** In a well-typed state of v0.13 whose tasks have their
binders apart, a task in status `run` or `srch` has a step with a program label. -/
theorem theorem2_13 (hP : P.Ok) (hvar : VariantsExist P) (hpv : ProcVariantsExist P)
    (hset : SetValuesExist P) (hbulk : BulkSetsExist P) (hinh : ExtInhabited P)
    (h : WTW13U P Δ S Pis) (hap : S.BindersApart) {i : Ident} {t : Task}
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
    exact progress_run13 hP hpv hbulk hinh h hap hi hd hU hty
  · simp only at hsrch
    subst hsrch
    exact progress_srch13 hP hvar hset hi hd hU hty (hinv Ξ A rfl)

/-- R-HALT-δ applies only when every task is suspended. -/
theorem theorem2_13_dead (hP : P.Ok) (hvar : VariantsExist P) (hpv : ProcVariantsExist P)
    (hset : SetValuesExist P) (hbulk : BulkSetsExist P) (hinh : ExtInhabited P)
    (h : WTW13U P Δ S Pis) (hap : S.BindersApart) (hdead : Step13 P S .dead none)
    {i : Ident} {t : Task} (hi : S.T i = some t) :
    t.st ≠ .run ∧ ∀ Ξ A, t.st ≠ .srch Ξ A := by
  cases hdead with
  | haltDead _ hno =>
    refine ⟨fun e => ?_, fun Ξ A e => ?_⟩
    · obtain ⟨ℓ, S', hs, _⟩ := theorem2_13 hP hvar hpv hset hbulk hinh h hap hi (Or.inl e)
      exact hno ⟨ℓ, i, S', hs⟩
    · obtain ⟨ℓ, S', hs, _⟩ :=
        theorem2_13 hP hvar hpv hset hbulk hinh h hap hi (Or.inr ⟨Ξ, A, e⟩)
      exact hno ⟨ℓ, i, S', hs⟩

end Progress2

end StreamLog
