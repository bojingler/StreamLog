/-
StreamLog v0.13.8, §4.3: Theorem 1 (subject reduction) for the states of v0.13.

If `Δ ⊢ S` and `S —ℓ→ S'`, then `Δ' ⊢ S'` for some `Δ' ⊇ Δ`. A step is a rule of §3.3
followed by settling (`TStep13`); the rule gives a state that is well-typed but need not be
settled (`rule13_preserves`, `WTW13U`), and settling makes it well-typed (`settle_wt`). The
initial state is well-typed (`initial_wt_13`). The rule cases use the effect lemmas of `Pres13Aux` and, for the residual
process, the typing steps of v0.12 (`PresAux`) and two new ones: the receive of a message
with capabilities (`typed_recv_step`) and the inversion of the send and receive forms.

Standing hypotheses: `P.Ok` and `P.OutcomesTyped` (the outcome a group reports is a value
of `std::outcome`).
-/
import StreamLog.Pres13Aux

namespace StreamLog

/-! ### The capability substitution of a receive -/

section RecvImage

theorem Cap.csubst_none' (w : Cap) : w.csubst (fun _ => none) = w := by
  cases w <;> rfl

/-- `[ȳ ↦ φ̄!]` maps `Π, ȳ : prom(σ̄)` onto `Π, φ̄! : prom(σ̄)`, injectively, and only to
futures of `φ̄`. -/
theorem recv_image : ∀ (ys : List Var) (φs : List Name) (σs : List Ty) (Pi : PCtx),
    ys.length = σs.length → φs.length = σs.length → ys.Nodup → φs.Nodup →
    (∀ y, y ∈ ys → Pi (.pvar y) = none) → (∀ φ, φ ∈ φs → Pi (.fut φ) = none) →
    PCtx.IsImage (CapSubst.zipL ys (φs.map Cap.fut)) (Pi.insL ((ys.map Cap.pvar).zip σs))
      (Pi.insL ((φs.map Cap.fut).zip σs)) ∧
    (CapSubst.zipL ys (φs.map Cap.fut)).InjOn (Pi.insL ((ys.map Cap.pvar).zip σs)) ∧
    (∀ u w, CapSubst.zipL ys (φs.map Cap.fut) u = some w → ∃ φ, w = .fut φ ∧ φ ∈ φs)
  | [], [], [], Pi, _, _, _, _, _, _ => by
    refine ⟨⟨fun w τ hw => ?_, fun w' τ hw' => ⟨w', ?_, hw'⟩⟩, fun w₁ w₂ _ _ e => ?_,
      fun u w e => ?_⟩
    · have e : CapSubst.zipL [] (List.map Cap.fut ([] : List Name)) = fun _ => none := rfl
      rw [e, Cap.csubst_none']; exact hw
    · have e : CapSubst.zipL [] (List.map Cap.fut ([] : List Name)) = fun _ => none := rfl
      rw [e, Cap.csubst_none']
    · have e' : CapSubst.zipL [] (List.map Cap.fut ([] : List Name)) = fun _ => none := rfl
      rw [e', Cap.csubst_none', Cap.csubst_none'] at e; exact e
    · cases e
  | y :: ys, φ :: φs, σ :: σs, Pi, h₁, h₂, hy, hφ, hpy, hpφ => by
    have hy' := List.nodup_cons.mp hy
    have hφ' := List.nodup_cons.mp hφ
    obtain ⟨himg, hinj, hrng⟩ := recv_image ys φs σs Pi (Nat.succ.inj h₁) (Nat.succ.inj h₂)
      hy'.2 hφ'.2 (fun y' h => hpy y' (List.mem_cons_of_mem _ h))
      (fun φ' h => hpφ φ' (List.mem_cons_of_mem _ h))
    have eρ : CapSubst.zipL (y :: ys) ((φ :: φs).map Cap.fut) =
        fun z => if z = y then some (Cap.fut φ) else (CapSubst.zipL ys (φs.map Cap.fut)) z := rfl
    have e₀ : Pi.insL (((y :: ys).map Cap.pvar).zip (σ :: σs)) = (Pi.insL ((ys.map Cap.pvar).zip σs)).ins (.pvar y) σ := rfl
    have e' : Pi.insL (((φ :: φs).map Cap.fut).zip (σ :: σs)) = (Pi.insL ((φs.map Cap.fut).zip σs)).ins (.fut φ) σ := rfl
    rw [eρ, e₀, e']
    have h₀y : (Pi.insL ((ys.map Cap.pvar).zip σs)) (.pvar y) = none := by
      cases hq : (Pi.insL ((ys.map Cap.pvar).zip σs)) (.pvar y) with
      | none => rfl
      | some τ =>
        exfalso
        rcases PCtx.insL_some hq with h | h
        · rw [List.zip_map_left] at h
          obtain ⟨⟨y', σ'⟩, hm, e⟩ := List.mem_map.mp h
          simp only [Prod.map, Prod.mk.injEq, id] at e
          exact hy'.1 (Cap.pvar.inj e.1 ▸ (List.of_mem_zip hm).1)
        · rw [hpy y List.mem_cons_self] at h; cases h
    have h'φ : (Pi.insL ((φs.map Cap.fut).zip σs)) (.fut φ) = none := by
      cases hq : (Pi.insL ((φs.map Cap.fut).zip σs)) (.fut φ) with
      | none => rfl
      | some τ =>
        exfalso
        rcases PCtx.insL_some hq with h | h
        · rw [List.zip_map_left] at h
          obtain ⟨⟨φ'', σ'⟩, hm, e⟩ := List.mem_map.mp h
          simp only [Prod.map, Prod.mk.injEq, id] at e
          exact hφ'.1 (Cap.fut.inj e.1 ▸ (List.of_mem_zip hm).1)
        · rw [hpφ φ List.mem_cons_self] at h; cases h
    have hcs : ∀ w : Cap, w ≠ .pvar y →
        w.csubst (fun z => if z = y then some (Cap.fut φ) else (CapSubst.zipL ys (φs.map Cap.fut)) z) = w.csubst (CapSubst.zipL ys (φs.map Cap.fut)) := by
      intro w hw
      cases w with
      | fut _ => rfl
      | pvar z =>
        have hz : z ≠ y := fun e => hw (e ▸ rfl)
        simp only [Cap.csubst, hz, ite_false]
    have hcy : (Cap.pvar y).csubst (fun z => if z = y then some (Cap.fut φ) else (CapSubst.zipL ys (φs.map Cap.fut)) z) =
        .fut φ := by simp [Cap.csubst]
    refine ⟨⟨fun w τ hw => ?_, fun w' τ hw' => ?_⟩, fun w₁ w₂ hw₁ hw₂ e => ?_, fun u w e => ?_⟩
    · by_cases ew : w = .pvar y
      · subst ew; rw [PCtx.ins_same] at hw; cases hw; rw [hcy, PCtx.ins_same]
      · rw [PCtx.ins_other _ ew] at hw
        rw [hcs w ew]
        have h' := himg.fwd w τ hw
        have hne : w.csubst (CapSubst.zipL ys (φs.map Cap.fut)) ≠ .fut φ := fun e => by rw [e, h'φ] at h'; cases h'
        rw [PCtx.ins_other _ hne]; exact h'
    · by_cases ew : w' = .fut φ
      · subst ew; rw [PCtx.ins_same] at hw'; cases hw'
        exact ⟨.pvar y, hcy, PCtx.ins_same _ _ _⟩
      · rw [PCtx.ins_other _ ew] at hw'
        obtain ⟨w, hwe, hw⟩ := himg.bwd w' τ hw'
        have hne : w ≠ .pvar y := fun e => by rw [e, h₀y] at hw; cases hw
        exact ⟨w, by rw [hcs w hne]; exact hwe, by rw [PCtx.ins_other _ hne]; exact hw⟩
    · by_cases e₁ : w₁ = .pvar y <;> by_cases e₂ : w₂ = .pvar y
      · exact e₁.trans e₂.symm
      · exfalso
        subst e₁
        rw [hcy, hcs w₂ e₂] at e
        rw [PCtx.ins_other _ e₂] at hw₂
        have h' := himg.ne_none hw₂
        rw [← e, h'φ] at h'; exact h' rfl
      · exfalso
        subst e₂
        rw [hcy, hcs w₁ e₁] at e
        rw [PCtx.ins_other _ e₁] at hw₁
        have h' := himg.ne_none hw₁
        rw [e, h'φ] at h'; exact h' rfl
      · rw [hcs w₁ e₁, hcs w₂ e₂] at e
        rw [PCtx.ins_other _ e₁] at hw₁; rw [PCtx.ins_other _ e₂] at hw₂
        exact hinj w₁ w₂ hw₁ hw₂ e
    · by_cases eu : u = y
      · simp only [eu, ite_true] at e; cases e; exact ⟨φ, rfl, List.mem_cons_self⟩
      · simp only [eu, ite_false] at e
        obtain ⟨φ', e', h'⟩ := hrng u w e
        exact ⟨φ', e', List.mem_cons_of_mem _ h'⟩
  | [], _ :: _, _, _, h₁, h₂, _, _, _, _ => by simp at h₁ h₂; omega
  | _ :: _, [], _, _, h₁, h₂, _, _, _, _ => by simp at h₁ h₂; omega
  | [], [], _ :: _, _, h₁, _, _, _, _, _ => by simp at h₁
  | _ :: _, _ :: _, [], _, h₁, _, _, _, _, _ => by simp at h₁

variable {D : Decls} {Δ : NCtx} {Γ : Ctx} {Pi : PCtx}

/-- (R-RECV), (R-ON-RECV): the continuation `P[x ↦ v, ȳ ↦ φ̄!]` is typed with the received
capabilities in `Π`. -/
theorem typed_recv_step {x : Var} {ys : List Var} {τ : Ty} {σs : List Ty} {Q : Proc}
    {m : Msg} (hQ : Typed D VSet.empty (Γ.ext x τ .g) Δ (Pi.insL ((ys.map Cap.pvar).zip σs)) Q)
    (hv : HasTy D Δ Ctx.empty m.v τ) (hlen : ys.length = σs.length)
    (hcl : m.caps.length = σs.length) (hnd : ys.Nodup) (hcnd : m.caps.Nodup)
    (hpv : ∀ y, Pi (.pvar y) = none) (hfut : ∀ φ, φ ∈ m.caps → Pi (.fut φ) = none)
    (hdom : ∀ φ, Pi.insL ((m.caps.map Cap.fut).zip σs) (.fut φ) ≠ none → Δ φ ≠ none) :
    Typed D VSet.empty Γ Δ (Pi.insL ((m.caps.map Cap.fut).zip σs)) (recvCont x ys m Q) := by
  have h₁ := typed_value_step hQ hv
  obtain ⟨himg, hinj, hrng⟩ := recv_image ys m.caps σs Pi hlen hcl hnd hcnd
    (fun y _ => hpv y) hfut
  refine h₁.csubst_gen' hinj himg (fun x' _ u _ e => ?_) (fun φ hφ => ?_)
  · obtain ⟨φ, e', _⟩ := hrng u _ e; cases e'
  · cases hq : Pi.insL ((m.caps.map Cap.fut).zip σs) (.fut φ) with
    | none => rfl
    | some σ =>
      exact absurd (h₁.bn_fresh φ hφ) (hdom φ (by rw [hq]; exact Option.some_ne_none _))

end RecvImage

/-! ### Inversion of the send and receive forms -/

section Views

variable {D : Decls} {O : VSet} {Δ : NCtx} {Γ : Ctx} {Pi : PCtx}

theorem PCtx.eraseL_nil' (Pi : PCtx) : Pi.eraseL [] = Pi := by
  funext v; simp [PCtx.eraseL]

/-- A typed send form: `k⟨t⟩` read as `k⟨t ; ⟩`. -/
theorem Typed.sendView_inv {Q₀ Q : Proc} {k t : Term} {ws : List Cap}
    (h : Typed D O Γ Δ Pi Q₀) (hv : Q₀.sendView = some (k, t, ws, Q)) :
    ∃ τ σs, (HasTy D Δ Γ k (.ch (τ.msgOf σs)) ∨ HasTy D Δ Γ k (.snd (τ.msgOf σs))) ∧
      HasTy D Δ Γ t τ ∧ ws.Nodup ∧ ws.length = σs.length ∧
      (∀ w σ, (w, σ) ∈ ws.zip σs → Pi w = some σ) ∧ Typed D O Γ Δ (Pi.eraseL ws) Q := by
  cases Q₀ with
  | act a Q' =>
    cases a with
    | send k' t' =>
      simp only [Proc.sendView, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hv
      cases h with
      | send hk _ ht _ hQ =>
        refine ⟨_, [], Or.inl hk, ht, List.nodup_nil, rfl, fun w σ h => ?_, ?_⟩
        · simp at h
        · rw [PCtx.eraseL_nil']; exact hQ
    | sendc k' t' ws' =>
      simp only [Proc.sendView, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hv
      cases h with
      | sendc hk _ ht _ hnd hlen hcaps hQ => exact ⟨_, _, hk, ht, hnd, hlen, hcaps, hQ⟩
    | _ => simp [Proc.sendView] at hv
  | _ => simp [Proc.sendView] at hv

/-- A typed receive form: `k(x)` read as `k(x ; )`. -/
theorem Typed.recvView_inv {Q₀ Q : Proc} {k : Term} {x : Var} {ys : List Var}
    (h : Typed D O Γ Δ Pi Q₀) (hv : Q₀.recvView = some (k, x, ys, Q)) :
    ∃ τ σs, (HasTy D Δ Γ k (.ch (τ.msgOf σs)) ∨ HasTy D Δ Γ k (.rcv (τ.msgOf σs))) ∧
      τ.NotMsg ∧ ys.Nodup ∧ ys.length = σs.length ∧
      Typed D O (Γ.ext x τ .g) Δ (Pi.insL ((ys.map Cap.pvar).zip σs)) Q := by
  cases Q₀ with
  | act a Q' =>
    cases a with
    | recv k' x' =>
      simp only [Proc.recvView, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hv
      cases h with
      | recv hk _ _ _ hτm hQ => exact ⟨_, [], Or.inl hk, hτm, List.nodup_nil, rfl, hQ⟩
    | _ => simp [Proc.recvView] at hv
  | recvc k' x' ys' Q' =>
    simp only [Proc.recvView, Option.some.injEq, Prod.mk.injEq] at hv
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hv
    cases h with
    | recvc hk _ _ _ _ hnd hlen hτm hQ =>
      exact ⟨_, _, hk, hτm, (List.nodup_cons.mp hnd).2, hlen, hQ⟩
  | _ => simp [Proc.recvView] at hv

/-- A typed `on` form. -/
theorem Typed.on_inv {k : Term} {x : Var} {ys : List Var} {Q₁ Q₂ : Proc}
    (h : Typed D O Γ Δ Pi (.on k x ys Q₁ Q₂)) :
    ∃ τ σs, (HasTy D Δ Γ k (.ch (τ.msgOf σs)) ∨ HasTy D Δ Γ k (.rcv (τ.msgOf σs))) ∧
      τ.NotMsg ∧ ys.Nodup ∧ ys.length = σs.length ∧
      Typed D O (Γ.ext x τ .g) Δ (Pi.insL ((ys.map Cap.pvar).zip σs)) Q₁ ∧
      Typed D O Γ Δ Pi Q₂ := by
  cases h with
  | on hk _ _ _ _ hnd hlen hτm hQ₁ hQ₂ =>
    exact ⟨_, _, hk, hτm, (List.nodup_cons.mp hnd).2, hlen, hQ₁, hQ₂⟩

end Views

end StreamLog

namespace StreamLog

theorem nodup_of_map_fut : ∀ {φs : List Name}, (φs.map Cap.fut).Nodup → φs.Nodup
  | [], _ => List.nodup_nil
  | φ :: φs, h => by
    have h' := List.nodup_cons.mp h
    exact List.nodup_cons.mpr ⟨fun hm => h'.1 (List.mem_map_of_mem hm), nodup_of_map_fut h'.2⟩

/-! ### The rules that rewrite one task -/

section Local

variable {P : Program} {Δ : NCtx} {S : State13} {Pis : Ident → PCtx}

theorem TaskTyped13.run' {Pi : PCtx} {Q : Proc}
    (h : ∃ Γ : Ctx, Γ.AllU ∧ Typed P.D VSet.empty Γ Δ Pi Q) :
    TaskTyped13 P Δ S Pi ⟨Q, .run⟩ :=
  ⟨h, trivial, fun Ξ A e => by cases e⟩

theorem TaskTyped13.susp' {Pi : PCtx} {Q : Proc} {s : Status}
    (h : ∃ Γ : Ctx, Γ.AllU ∧ Typed P.D VSet.empty Γ Δ Pi Q) (hcoh : StatusCoh13 S Q s)
    (hs : ∀ Ξ A, s ≠ .srch Ξ A) : TaskTyped13 P Δ S Pi ⟨Q, s⟩ :=
  ⟨h, hcoh, fun Ξ A e => absurd e (hs Ξ A)⟩

theorem TaskTyped13.srch' {Pi : PCtx} {Q : Proc} {Ξ : Stack} {A : List Term}
    (h : ∃ Γ : Ctx, Γ.AllU ∧ Typed P.D VSet.empty Γ Δ Pi Q) (hinv : SearchInv P Q Ξ A) :
    TaskTyped13 P Δ S Pi ⟨Q, .srch Ξ A⟩ := by
  refine ⟨h, ?_, fun Ξ' A' e => ?_⟩
  · obtain ⟨p, ū, ot, _, hq, _⟩ := hinv
    show ∃ p ū ot, QForm Q p ū ot
    exact ⟨p, ū, ot, hq⟩
  · have e' : Status.srch Ξ A = Status.srch Ξ' A' := e
    cases e'
    exact hinv

/-- The names a receiver's new context holds are in the world. -/
theorem WTW13U.recv_dom (h : WTW13U P Δ S Pis) {i : Ident} {m : Msg} {σs : List Ty}
    (hz : ∀ φ σ, (φ, σ) ∈ m.caps.zip σs → Δ φ = some (.fut σ)) :
    ∀ φ, (Pis i).insL ((m.caps.map Cap.fut).zip σs) (.fut φ) ≠ none → Δ φ ≠ none := by
  intro φ hφ
  cases hq : (Pis i).insL ((m.caps.map Cap.fut).zip σs) (.fut φ) with
  | none => exact absurd hq hφ
  | some τ =>
    rcases PCtx.insL_some hq with h' | h'
    · obtain ⟨φ', e, hz'⟩ := mem_zip_map_fut h'
      cases e
      rw [hz _ _ hz']; exact Option.some_ne_none _
    · rw [(h.taskOwn i φ τ h').2]; exact Option.some_ne_none _

/-- The first message of a typed mailbox, read at a receive position typed at
`τ ; prom(σ̄)`: its value has type `τ` and its capabilities the types `σ̄`. -/
theorem WTW13U.first_msg (h : WTW13U P Δ S Pis) {c k : Name} {mb : MBox} {m : Msg}
    {q : List Msg} (hc : S.M c = some mb) (hpos : mb.RecvPos c k) (hq : mb.q = m :: q)
    {Γ : Ctx} {τ : Ty} {σs : List Ty} (hτm : τ.NotMsg)
    (hk : HasTy P.D Δ Γ (.name k) (.ch (τ.msgOf σs)) ∨
      HasTy P.D Δ Γ (.name k) (.rcv (τ.msgOf σs))) :
    HasTy P.D Δ Ctx.empty m.v τ ∧ m.caps.Nodup ∧ m.caps.length = σs.length ∧
      (∀ φ σ, (φ, σ) ∈ m.caps.zip σs → Δ φ = some (.fut σ)) ∧
      (∀ φ, φ ∈ m.caps → MsgOwns S φ) := by
  obtain ⟨τc, σsc, hΔc, _, hendsc, hmsgs⟩ := h.mbox c mb hc
  have hm : m ∈ mb.q := by rw [hq]; exact List.mem_cons_self
  obtain ⟨hv, hcnd, hcl, hz⟩ := hmsgs m hm
  have e := recv_chan_type hΔc hendsc hpos hk
  obtain ⟨rfl, rfl⟩ := Ty.msgOf_inj hτm hv.notMsg_empty e
  exact ⟨hv, hcnd, hcl, hz, fun φ hφ => ⟨c, mb, m, hc, hm, hφ⟩⟩

/-- An input from `Ext` on a receive position of `c`: no promises, the type of `c`. -/
theorem ext_input_type {D : Decls} {Γ : Ctx} {c : Name} {τ τ' : Ty} {σs : List Ty}
    {ys : List Var} (hΔc : Δ c = some (.ch τ)) (hys : ys = []) (hlen : ys.length = σs.length)
    (hk : HasTy D Δ Γ (.name c) (.ch (τ'.msgOf σs)) ∨ HasTy D Δ Γ (.name c) (.rcv (τ'.msgOf σs))) :
    τ' = τ ∧ σs = [] := by
  subst hys
  have hσ : σs = [] := by
    cases σs with
    | nil => rfl
    | cons _ _ => simp at hlen
  subst hσ
  rcases hk with hk | hk
  · cases hk with | chan h' => rw [hΔc] at h'; cases h'; exact ⟨rfl, rfl⟩
  · cases hk with | rcvEnd h' => rw [hΔc] at h'; cases h'

/-- **Theorem 1 for the rules that rewrite one task** (§3.3, §3.5 of v0.13): R-NEWC (with
and without ends), R-NEWF, R-EXISTS, R-UNIFY, R-SEND, R-SEND-BLK, R-OUT, R-RECV,
R-RECV-EMPTY, R-IN, R-ON-RECV, R-ON-EMPTY, R-ON-END, R-ON-IN, R-BIND, R-WAIT-READY,
R-WAIT-SUSP, R-WAKE (three forms), R-PROC, R-QUERY, R-SEARCH, R-ONCE-YES, R-IF-YES,
R-IF-NO, R-ALL-ANS, R-ALL-DONE, R-GPU-ALL and R-TAB-ALL. -/
theorem lstep13_preserves (hP : P.Ok) (h : WTW13U P Δ S Pis) {i : Ident} {t : Task}
    (hi : S.T i = some t) {ℓ : Label13} {Φ' : FStore} {M' : Name → Option MBox} {t' : Task}
    (hl : LStep13 P S (Others13 S i) t ℓ Φ' M' t') :
    ∃ Δ' Pis', Δ.Le Δ' ∧ WTW13U P Δ' { S with Φ := Φ', M := M', T := setAt S.T i (some t') }
      Pis' := by
  have hmgu : MguTyped P.D := mguTyped P.D
  have htt := h.tasks i t hi
  obtain ⟨Γ, hU, hty⟩ := htt.proc
  have hsame : ∀ t'' : Task, TaskTyped13 P Δ S (Pis i) t'' →
      ∃ Δ' Pis', Δ.Le Δ' ∧
        WTW13U P Δ' { S with Φ := S.Φ, M := S.M, T := setAt S.T i (some t'') } Pis' :=
    fun t'' ht'' => ⟨Δ, Pis, NCtx.Le.refl Δ,
      h.upd_task hi (some t'') (fun t₀ e => by cases e; exact ht'') (fun e => by cases e)⟩
  cases hl with
  | @newc c τ κ Q hun hoth =>
    have hty' : Typed P.D VSet.empty Γ Δ (Pis i) (.newc c τ κ Q) := hty
    cases hty' with
    | newc hc hQ =>
      exact ⟨_, Pis, (chanWorld_facts (μ := τ) (e := none) hc (fun _ _ e => by cases e)).1,
        h.new_chan hi hun hoth (e := none) trivial τ κ (TaskTyped13.run' ⟨Γ, hU, hQ⟩)⟩
  | @newce c cp cm τ κ Q hun hunp hunm d₁ d₂ d₃ hoth hothp hothm =>
    have hty' : Typed P.D VSet.empty Γ Δ (Pis i) (.newce c cp cm τ κ Q) := hty
    cases hty' with
    | newce hc hcp hcm _ _ _ hQ =>
      exact ⟨_, Pis, (chanWorld_facts (μ := τ) (e := some (cp, cm)) hc
          (fun _ _ e => by cases e; exact ⟨hcp, hcm, d₁, d₂, d₃⟩)).1,
        h.new_chan hi hun hoth (e := some (cp, cm)) ⟨hunp, hunm, d₁, d₂, d₃, hothp, hothm⟩ τ κ
          (TaskTyped13.run' ⟨Γ, hU, hQ⟩)⟩
  | @newf φ τ Q hun hoth =>
    have hty' : Typed P.D VSet.empty Γ Δ (Pis i) (.newf φ τ Q) := hty
    cases hty' with
    | newf hφ _ hQ =>
      exact ⟨_, _, NCtx.le_ext hφ (.fut τ),
        h.new_fut hi hun hoth τ (TaskTyped13.run' ⟨Γ, hU, hQ⟩)⟩
  | @ex x τ Q x' h₁ h₂ =>
    have hty' : Typed P.D VSet.empty Γ Δ (Pis i) (.ex x τ Q) := hty
    exact hsame _ (TaskTyped13.run' (typed_ex_step hU hty' h₁ h₂))
  | @unify t₁ t₂ Q θ hθ =>
    have hty' : Typed P.D VSet.empty Γ Δ (Pis i) (.act (.unify t₁ t₂) Q) := hty
    exact hsame _ (TaskTyped13.run' (typed_unify_step hmgu hU hty' hθ))
  | @send Q₀ Q k c tm ws φs mb hview hc hpos hroom _ ht0 hws =>
    obtain ⟨τ, σs, hk, htm, hnd, hlen, hcaps, hQ⟩ := hty.sendView_inv hview
    subst hws
    obtain ⟨τc, σsc, hΔc, _, hendsc, _⟩ := h.mbox c mb hc
    have eμ := send_chan_type hΔc hendsc hpos hk
    have hμ : Δ c = some (.ch (τ.msgOf σs)) := by rw [eμ]; exact hΔc
    have htm' : HasTy P.D Δ Ctx.empty tm τ :=
      htm.of_no_vars (fun x hx => by rw [ht0] at hx; cases hx) Ctx.empty
    exact ⟨Δ, _, NCtx.Le.refl Δ,
      h.send hi hc hroom htm' hμ (nodup_of_map_fut hnd) (by rw [← hlen, List.length_map])
        (fun φ σ hz => hcaps _ _ (by
          rw [List.zip_map_left]; exact List.mem_map_of_mem (f := Prod.map Cap.fut id) hz))
        (TaskTyped13.run' ⟨Γ, hU, hQ⟩) _ rfl rfl rfl⟩
  | @sendBlk Q₀ Q k c tm ws mb hview hc hbase _ _ =>
    exact hsame _ (TaskTyped13.susp' ⟨Γ, hU, hty⟩ ⟨mb, hc, k, tm, ws, Q, hview, hbase⟩
      (fun Ξ A e => by cases e))
  | @out Q₀ Q c tm hview _ _ =>
    obtain ⟨_, _, _, _, _, _, _, hQ⟩ := hty.sendView_inv hview
    rw [PCtx.eraseL_nil'] at hQ
    exact hsame _ (TaskTyped13.run' ⟨Γ, hU, hQ⟩)
  | @recv Q₀ Q k c x ys mb m q hview hc hpos hq =>
    obtain ⟨τ, σs, hk, hτm, hnd, hlen, hQ⟩ := hty.recvView_inv hview
    obtain ⟨hv, hcnd, hcl, hz, hown⟩ := h.first_msg hc hpos hq hτm hk
    have hrt := typed_recv_step hQ hv hlen hcl hnd hcnd (h.pvar i)
      (fun φ hφ => by
        cases hp : Pis i (.fut φ) with
        | none => rfl
        | some σ => exact absurd (hown φ hφ) (h.tm i φ (by rw [hp]; exact Option.some_ne_none _)))
      (h.recv_dom hz)
    exact ⟨Δ, _, NCtx.Le.refl Δ,
      h.recv hi hc hcl hz { mb with q := q } hq rfl rfl (TaskTyped13.run' ⟨Γ, hU, hrt⟩)⟩
  | @recvEmpty Q₀ Q k c x ys mb hview hc hbase _ _ =>
    exact hsame _ (TaskTyped13.susp' ⟨Γ, hU, hty⟩ ⟨mb, hc, Or.inl ⟨k, x, ys, Q, hview, hbase⟩⟩
      (fun Ξ A e => by cases e))
  | @inp Q₀ Q c x v τ hview hext hv =>
    obtain ⟨τ', σs, hk, _, _, hlen, hQ⟩ := hty.recvView_inv hview
    obtain ⟨rfl, rfl⟩ := ext_input_type (h.agree c _ hext) rfl hlen hk
    have hv' : HasTy P.D Δ Ctx.empty v τ' :=
      hv.weaken_names (fun n σ hn => by rw [NCtx.empty_apply] at hn; cases hn)
    exact hsame _ (TaskTyped13.run' ⟨Γ, hU, typed_value_step hQ hv'⟩)
  | @onRecv k c x ys Q₁ Q₂ mb m q hc hpos hq =>
    obtain ⟨τ, σs, hk, hτm, hnd, hlen, hQ₁, _⟩ := hty.on_inv
    obtain ⟨hv, hcnd, hcl, hz, hown⟩ := h.first_msg hc hpos hq hτm hk
    have hrt := typed_recv_step hQ₁ hv hlen hcl hnd hcnd (h.pvar i)
      (fun φ hφ => by
        cases hp : Pis i (.fut φ) with
        | none => rfl
        | some σ => exact absurd (hown φ hφ) (h.tm i φ (by rw [hp]; exact Option.some_ne_none _)))
      (h.recv_dom hz)
    exact ⟨Δ, _, NCtx.Le.refl Δ,
      h.recv hi hc hcl hz { mb with q := q } hq rfl rfl (TaskTyped13.run' ⟨Γ, hU, hrt⟩)⟩
  | @onEmpty k c x ys Q₁ Q₂ mb hc hbase _ _ =>
    exact hsame _ (TaskTyped13.susp' ⟨Γ, hU, hty⟩
      ⟨mb, hc, Or.inr ⟨k, x, ys, Q₁, Q₂, rfl, hbase⟩⟩ (fun Ξ A e => by cases e))
  | @onEnd k c x ys Q₁ Q₂ mb _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, hQ₂⟩ := hty.on_inv
    exact hsame _ (TaskTyped13.run' ⟨Γ, hU, hQ₂⟩)
  | @onIn c x Q₁ Q₂ v τ hext hv =>
    obtain ⟨τ', σs, hk, _, _, hlen, hQ₁, _⟩ := hty.on_inv
    obtain ⟨rfl, rfl⟩ := ext_input_type (h.agree c _ hext) rfl hlen hk
    have hv' : HasTy P.D Δ Ctx.empty v τ' :=
      hv.weaken_names (fun n σ hn => by rw [NCtx.empty_apply] at hn; cases hn)
    exact hsame _ (TaskTyped13.run' ⟨Γ, hU, typed_value_step hQ₁ hv'⟩)
  | @bind φ tm Q hΦ ht0 =>
    have hty' : Typed P.D VSet.empty Γ Δ (Pis i) (.act (.bind (.fut φ) tm) Q) := hty
    cases hty' with
    | bind hw htm _ hQ =>
      exact ⟨Δ, _, NCtx.Le.refl Δ, h.bind hi hw
        (htm.of_no_vars (fun x hx => by rw [ht0] at hx; cases hx) Ctx.empty)
        (TaskTyped13.run' ⟨Γ, hU, hQ⟩)⟩
  | @waitReady φ x Q v hΦ =>
    have hty' : Typed P.D VSet.empty Γ Δ (Pis i) (.act (.wait (.name φ) x) Q) := hty
    cases hty' with
    | wait hk _ _ _ hQ =>
      cases hk with
      | fut hΔφ =>
        obtain ⟨τ₀, hΔ₀, hval⟩ := h.store φ (.val v) hΦ
        have e₀ := Ty.fut.inj (Option.some.inj (hΔ₀.symm.trans hΔφ))
        have hv := hval v rfl
        rw [e₀] at hv
        exact hsame _ (TaskTyped13.run' ⟨Γ, hU, typed_value_step hQ hv⟩)
  | @waitSusp φ x Q hΦ =>
    exact hsame _ (TaskTyped13.susp' ⟨Γ, hU, hty⟩ ⟨x, Q, rfl⟩ (fun Ξ A e => by cases e))
  | @wakeF Q φ f _ _ => exact hsame _ (TaskTyped13.run' ⟨Γ, hU, hty⟩)
  | @wakeC Q c mb _ _ => exact hsame _ (TaskTyped13.run' ⟨Γ, hU, hty⟩)
  | @wakeB Q c mb _ _ => exact hsame _ (TaskTyped13.run' ⟨Γ, hU, hty⟩)
  | @proc q es Q ys B hv hfr hbn =>
    have hty' : Typed P.D VSet.empty Γ Δ (Pis i) (.act (.call q es) Q) := hty
    exact hsame _ (TaskTyped13.run' (typed_proc_step hP h.agree hU hty' hv hfr (h.pvar i)
      (fun c hc => ⟨(h.unalloc (hbn c hc).1).1, (h.unalloc (hbn c hc).1).2.1 i, (hbn c hc).2⟩)))
  | @query H p ū ot hq =>
    refine hsame _ (TaskTyped13.srch' ⟨Γ, hU, hty⟩ ⟨p, ū, ot, [], hq, Star.refl, ?_⟩)
    cases ot with
    | none => exact ⟨rfl, rfl⟩
    | some tm =>
      show ∀ v, v ∈ ([] : List Term) ↔ ∃ η, η ∈ ([] : List Subst) ∧ v = tm.subst η
      intro v
      constructor
      · intro hv
        cases hv
      · rintro ⟨η, hη, _⟩
        cases hη
  | @search H p ū ot Ξ Ξ' A hq hs =>
    obtain ⟨p', ū', ot', Y, hq', htrav, hA⟩ := htt.inv Ξ A rfl
    exact hsame _ (TaskTyped13.srch' ⟨Γ, hU, hty⟩
      ⟨p', ū', ot', Y, hq', Star.tail htrav (DStep.step hs), hA⟩)
  | @onceYes p ū Q r Ξ A θ hθ =>
    have hty' : Typed P.D VSet.empty Γ Δ (Pis i) (.act (.once p ū) Q) := hty
    obtain ⟨p', ū', ot', Y, hq', htrav, _⟩ := htt.inv ((r, .nil) :: Ξ) A rfl
    have hq'' : QForm (.act (.once p ū) Q) p' ū' ot' := hq'
    cases hq'' with
    | once =>
      cases hty' with
      | once hq hQ =>
        exact hsame _ (TaskTyped13.run' (typed_answer_step hP hmgu hU hq htrav hθ hQ))
  | @ifYes p ū Q₁ Q₂ r Ξ A θ hθ =>
    have hty' : Typed P.D VSet.empty Γ Δ (Pis i) (.ite p ū Q₁ Q₂) := hty
    obtain ⟨p', ū', ot', Y, hq', htrav, _⟩ := htt.inv ((r, .nil) :: Ξ) A rfl
    have hq'' : QForm (.ite p ū Q₁ Q₂) p' ū' ot' := hq'
    cases hq'' with
    | ite =>
      cases hty' with
      | ite hq hQ₁ _ =>
        exact hsame _ (TaskTyped13.run' (typed_answer_step hP hmgu hU hq htrav hθ hQ₁))
  | @ifNo p ū Q₁ Q₂ A =>
    have hty' : Typed P.D VSet.empty Γ Δ (Pis i) (.ite p ū Q₁ Q₂) := hty
    cases hty' with
    | ite _ _ hQ₂ => exact hsame _ (TaskTyped13.run' ⟨Γ, hU, hQ₂⟩)
  | @allAns d tm p ū Q r Ξ A η hη =>
    obtain ⟨p', ū', ot', Y, hq', htrav, hA⟩ := htt.inv ((r, .nil) :: Ξ) A rfl
    have hq'' : QForm (.act (.all .dfs d tm p ū) Q) p' ū' ot' := hq'
    cases hq'' with
    | all =>
      have hA' : ∀ v, v ∈ A ↔ ∃ η', η' ∈ Y ∧ v = tm.subst η' := hA
      refine hsame _ (TaskTyped13.srch' ⟨Γ, hU, hty⟩
        ⟨_, _, some tm, Y ++ [η], QForm.all, Star.tail htrav (DStep.yield hη), ?_⟩)
      show ∀ v, v ∈ A ++ [tm.subst η] ↔ ∃ η', η' ∈ Y ++ [η] ∧ v = tm.subst η'
      intro v
      constructor
      · intro hv
        rcases List.mem_append.mp hv with hv | hv
        · obtain ⟨η', a₁, a₂⟩ := (hA' v).mp hv
          exact ⟨η', List.mem_append.mpr (Or.inl a₁), a₂⟩
        · exact ⟨η, List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)),
            List.mem_singleton.mp hv⟩
      · rintro ⟨η', a₁, a₂⟩
        rcases List.mem_append.mp a₁ with a₁ | a₁
        · exact List.mem_append.mpr (Or.inl ((hA' v).mpr ⟨η', a₁, a₂⟩))
        · rw [List.mem_singleton.mp a₁] at a₂
          exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr a₂))
  | @allDone d tm p ū Q A s θ hs hθ =>
    have hty' : Typed P.D VSet.empty Γ Δ (Pis i) (.act (.all .dfs d tm p ū) Q) := hty
    obtain ⟨p', ū', ot', Y, hq', htrav, hA⟩ := htt.inv [] A rfl
    have hq'' : QForm (.act (.all .dfs d tm p ū) Q) p' ū' ot' := hq'
    cases hq'' with
    | all =>
      have hA' : ∀ v, v ∈ A ↔ ∃ η', η' ∈ Y ∧ v = tm.subst η' := hA
      exact hsame _ (TaskTyped13.run' (typed_all_done hP hmgu hU hty' htrav hA' hs hθ))
  | @bulkAll kd d tm p ū Q s θ hkd hs hθ =>
    have hty' : Typed P.D VSet.empty Γ Δ (Pis i) (.act (.all kd d tm (.user p) ū) Q) := hty
    exact hsame _ (TaskTyped13.run' (typed_bulk_all hP hmgu hU hty' hs hθ))

end Local

end StreamLog

namespace StreamLog

/-! ### The transitions of a task -/

section Rules

variable {P : Program} {Δ : NCtx} {S : State13} {Pis : Ident → PCtx}

/-- The spawned or grouped call `q(ē)` is typed with the capabilities it is given. -/
theorem typed_spawned {D : Decls} {Γ : Ctx} {Pi : PCtx} {q : Ref} {sig : List ParamTy}
    {es : List Actual} (hs : D.HasProcSig q sig) (ha : PArgs D Δ Γ sig es)
    (hnd : ((pCaps sig es).map Prod.fst).Nodup)
    (hcaps : ∀ w τ, (w, τ) ∈ pCaps sig es → Pi w = some τ) :
    Typed D VSet.empty Γ Δ (Pi.restrictL ((pCaps sig es).map Prod.fst))
      (.act (.call q es) .nil) := by
  refine .call hs ha hnd (fun w τ hw => ?_) (.nil (fun x hx => False.elim hx) (fun w => ?_))
  · rw [PCtx.restrictL_of_mem (List.mem_map.mpr ⟨(w, τ), hw, rfl⟩)]
    exact hcaps w τ hw
  · by_cases hw : w ∈ (pCaps sig es).map Prod.fst
    · exact PCtx.eraseL_of_mem hw
    · rw [PCtx.eraseL_of_not_mem hw]
      exact PCtx.restrictL_of_not_mem hw

theorem PCtx.erase_eraseL (Pi : PCtx) (w : Cap) (ws : List Cap) :
    (Pi.erase w).eraseL ws = Pi.eraseL (w :: ws) := by
  funext v
  simp only [PCtx.eraseL, PCtx.erase, List.mem_cons]
  by_cases h₁ : v ∈ ws <;> by_cases h₂ : v = w <;> simp [h₁, h₂]

theorem WTW13U.of_eq {S' : State13} (h : WTW13U P Δ S Pis) (e : S = S') : WTW13U P Δ S' Pis :=
  e ▸ h

/-- **Theorem 1 for one rule** (§3.3 of v0.13, before settling): a rule takes a well-typed
state to one that is well typed but for the members of its groups. -/
theorem rule13_preserves (hP : P.Ok) (h : WTW13U P Δ S Pis) {ℓ : Label13} {i : Ident}
    {S'' : State13} (hr : Rule13 P S ℓ i S'') :
    ∃ Δ' Pis', Δ.Le Δ' ∧ WTW13U P Δ' S'' Pis' := by
  cases hr with
  | «local» hi _ hl => exact lstep13_preserves hP h hi hl
  | @done i hi _ =>
    obtain ⟨Γ, hU, hty⟩ := (h.tasks i _ hi).proc
    have hty' : Typed P.D VSet.empty Γ Δ (Pis i) .nil := hty
    cases hty' with
    | nil _ hpi =>
      exact ⟨Δ, Pis, NCtx.Le.refl Δ,
        h.upd_task hi none (fun t' e => by cases e) (fun _ => hpi)⟩
  | @par i j k Q₁ Q₂ hi _ hj hk hjk =>
    obtain ⟨Γ, hU, hty⟩ := (h.tasks i _ hi).proc
    have hty' : Typed P.D VSet.empty Γ Δ (Pis i) (.par Q₁ Q₂) := hty
    cases hty' with
    | @par _ _ _ Pi₁ Pi₂ _ _ hs h₁ h₂ =>
      -- the task moves from `i` to `j` with all its capabilities
      have hs₁ : (Pis i).Split PCtx.empty (Pis i) := fun w => Or.inl ⟨rfl, rfl⟩
      have w₁ := h.split_task hi hj hs₁ none (fun t₁ e => by cases e) (fun _ w => rfl)
        (TaskTyped13.run' (Pi := Pis i) (S := S) ⟨Γ, hU, hty⟩) (S.grp i)
        (fun g' hg => h.grpOfTask i _ g' hi hg)
      have hij : i ≠ j := fun e => by rw [e, hj] at hi; cases hi
      have hj' : setAt (setAt S.T i none) j (some ⟨.par Q₁ Q₂, .run⟩) j =
          some ⟨.par Q₁ Q₂, .run⟩ := setAt_same _ _ _
      have hk' : setAt (setAt S.T i none) j (some ⟨.par Q₁ Q₂, .run⟩) k = none := by
        rw [setAt_other _ _ (fun e => hjk e.symm)]
        by_cases hki : k = i
        · rw [hki, setAt_same]
        · rw [setAt_other _ _ hki]; exact hk
      have hs₂ : (updPis (updPis Pis i PCtx.empty) j (Pis i) j).Split Pi₁ Pi₂ := by
        rw [updPis_same]; exact hs
      have w₂ := w₁.split_task hj' hk' hs₂ (some ⟨Q₁, .run⟩)
        (fun t₁ e => by cases e; exact TaskTyped13.run' ⟨Γ, hU, h₁⟩)
        (fun e => by cases e) (TaskTyped13.run' ⟨Γ, hU, h₂⟩) (S.grp i)
        (fun g' hg => h.grpOfTask i _ g' hi hg)
      exact ⟨Δ, _, NCtx.Le.refl Δ, w₂.of_eq (by simp only [setAt_setAt])⟩
  | @spawn i j q es Q hi _ hj =>
    obtain ⟨Γ, hU, hty⟩ := (h.tasks i _ hi).proc
    have hty' : Typed P.D VSet.empty Γ Δ (Pis i) (.act (.spawn q es) Q) := hty
    cases hty' with
    | @spawn _ _ _ _ sig _ _ hs hall ha hnd hcaps hQ =>
      have hsplit := (PCtx.split_restrictL (Pis i) ((pCaps sig es).map Prod.fst)).symm
      exact ⟨Δ, _, NCtx.Le.refl Δ, h.split_task hi hj hsplit (some ⟨Q, .run⟩)
        (fun t₁ e => by cases e; exact TaskTyped13.run' ⟨Γ, hU, hQ⟩)
        (fun e => by cases e) (TaskTyped13.run' ⟨Γ, hU, typed_spawned hs ha hnd hcaps⟩)
        (S.grp i) (fun g' hg => h.grpOfTask i _ g' hi hg)⟩
  | @group i j hg φ q es Q hi hnd hj hG =>
    obtain ⟨Γ, hU, hty⟩ := (h.tasks i _ hi).proc
    have hty' : Typed P.D VSet.empty Γ Δ (Pis i) (.act (.group (.fut φ) q es) Q) := hty
    cases hty' with
    | @group _ _ _ _ _ sig _ _ hs hall ha hnd' hcaps hwn hw hQ =>
      -- first the capability of the group, then the split of a spawn
      have hcaps' : ∀ w τ, (w, τ) ∈ pCaps sig es → (Pis i).erase (.fut φ) w = some τ := by
        intro w τ hm
        have hne : w ≠ .fut φ := fun e => hwn (e ▸ List.mem_map.mpr ⟨(w, τ), hm, rfl⟩)
        rw [PCtx.erase_other hne]; exact hcaps w τ hm
      have hQ' : Typed P.D VSet.empty Γ Δ (((Pis i).erase (.fut φ)).eraseL
          ((pCaps sig es).map Prod.fst)) Q := by
        rw [PCtx.erase_eraseL]; exact hQ
      have hsp : Typed P.D VSet.empty Γ Δ ((Pis i).erase (.fut φ)) (.act (.spawn q es) Q) :=
        .spawn hs hall ha hnd' hcaps' hQ'
      have w₁ := h.grp_new hi hnd hw hG (TaskTyped13.run' ⟨Γ, hU, hsp⟩)
      have hij : i ≠ j := fun e => by rw [e, hj] at hi; cases hi
      have hi₁ : setAt S.T i (some ⟨.act (.spawn q es) Q, .run⟩) i =
          some ⟨.act (.spawn q es) Q, .run⟩ := setAt_same _ _ _
      have hj₁ : setAt S.T i (some ⟨.act (.spawn q es) Q, .run⟩) j = none := by
        rw [setAt_other _ _ (fun e => hij e.symm)]; exact hj
      have hsplit := (PCtx.split_restrictL
        (updPis Pis i ((Pis i).erase (.fut φ)) i) ((pCaps sig es).map Prod.fst)).symm
      have w₂ := w₁.split_task (t₀ := ⟨.act (.spawn q es) Q, .run⟩) hi₁ hj₁ hsplit
        (some ⟨Q, .run⟩)
        (fun t₁ e => by cases e; rw [updPis_same]; exact TaskTyped13.run' ⟨Γ, hU, hQ'⟩)
        (fun e => by cases e)
        (by rw [updPis_same]; exact TaskTyped13.run' ⟨Γ, hU, typed_spawned hs ha hnd' hcaps'⟩)
        (some hg) (fun g' e => by
          cases e
          show setAt S.G hg _ hg ≠ none
          rw [setAt_same]; exact Option.some_ne_none _)
      exact ⟨Δ, _, NCtx.Le.refl Δ, w₂.of_eq (by simp only [State13.withTG, setAt_setAt])⟩
  | @error i t e hi _ hraise _ =>
    obtain ⟨Γ, hU, hty⟩ := (h.tasks i t hi).proc
    exact ⟨Δ, _, NCtx.Le.refl Δ, h.remove hi (lemma2_iii hty) e (G' := S.G)
      (fun _ => rfl) (fun _ => rfl)
      (fun h₀ g₀ ge ge' ha hg hm hh => h.grpMarked h₀ g₀ ge ge' (Anc.congr' ha rfl) hg hm hh)⟩
  | @caught i t e g hi _ hraise hgi =>
    obtain ⟨Γ, hU, hty⟩ := (h.tasks i t hi).proc
    exact ⟨Δ, _, NCtx.Le.refl Δ, h.remove hi (lemma2_iii hty) e (G' := markG S g e)
      (markG_par g e) (markG_cap g e) (h.markG_marked g e rfl)⟩
  | @wakeDoomed i Q s hi _ _ =>
    obtain ⟨Γ, hU, hty⟩ := (h.tasks i _ hi).proc
    exact ⟨Δ, Pis, NCtx.Le.refl Δ, h.upd_task hi (some ⟨Q, .run⟩)
      (fun t' e => by cases e; exact TaskTyped13.run' ⟨Γ, hU, hty⟩) (fun e => by cases e)⟩
  | @kill i Q s hi _ _ =>
    obtain ⟨Γ, hU, hty⟩ := (h.tasks i _ hi).proc
    exact ⟨Δ, _, NCtx.Le.refl Δ, h.remove (t := ⟨Q, s⟩) hi (lemma2_iii hty) .aborted
      (G' := S.G) (fun _ => rfl) (fun _ => rfl)
      (fun h₀ g₀ ge ge' ha hg hm hh => h.grpMarked h₀ g₀ ge ge' (Anc.congr' ha rfl) hg hm hh)⟩

/-- A step ends in a well-typed state, so in a settled one, also when the state before it was
not settled. -/
theorem tstep13_wt (hP : P.Ok) (hout : P.OutcomesTyped) (h : WTW13U P Δ S Pis)
    {ℓ : Label13} {i : Ident} {S' : State13} (hs : TStep13 P S ℓ i S') :
    ∃ Δ', Δ.Le Δ' ∧ WT13 P Δ' S' := by
  obtain ⟨S'', hr, rfl⟩ := hs
  obtain ⟨Δ', Pis', hle, h'⟩ := rule13_preserves hP h hr
  exact ⟨Δ', hle, Pis', settle_wt hout h'⟩

/-- **Theorem 1 (subject reduction), v0.13.** If `Δ ⊢ S` and `S —ℓ→ S'` (a rule followed
by settling), then `Δ' ⊢ S'` for some `Δ' ⊇ Δ`. Under `P.Ok` and `P.OutcomesTyped`. -/
theorem theorem1_13 (hP : P.Ok) (hout : P.OutcomesTyped) (h : WTW13 P Δ S Pis)
    {ℓ : Label13} {i : Ident} {S' : State13} (hs : TStep13 P S ℓ i S') :
    ∃ Δ', Δ.Le Δ' ∧ WT13 P Δ' S' :=
  tstep13_wt hP hout h.toWTW13U hs

/-- Theorem 1 along a sequence of steps. -/
theorem theorem1_13_star (hP : P.Ok) (hout : P.OutcomesTyped) {S : State13}
    (h : WT13 P Δ S) {S' : State13} (hs : Star (fun A B => ∃ ℓ i, TStep13 P A ℓ i B) S S') :
    ∃ Δ', Δ.Le Δ' ∧ WT13 P Δ' S' := by
  induction hs with
  | refl => exact ⟨Δ, NCtx.Le.refl Δ, h⟩
  | tail _ hst ih =>
    obtain ⟨Δ₁, hle₁, Pis₁, h₁⟩ := ih
    obtain ⟨ℓ, i, hst'⟩ := hst
    obtain ⟨Δ₂, hle₂, h₂⟩ := theorem1_13 hP hout h₁ hst'
    exact ⟨Δ₂, fun n σ hn => hle₂ n σ (hle₁ n σ hn), h₂⟩

end Rules

/-! ### The initial state -/

/-- `⟨∅, ∅, {⟨P₀, run⟩}⟩`: the main process as the only task, in no group. -/
def State13.initial (P₀ : Proc) (i₀ : Ident) : State13 :=
  ⟨fun _ => none, fun _ => none, setAt (fun _ => none) i₀ (some ⟨P₀, .run⟩), fun _ => none,
    fun _ => none⟩

/-- `Δ₀ ⊢ ⟨∅, ∅, {⟨P₀, run⟩}⟩` for a well-typed main process, with `Π = ∅` (§4.1): the initial
state is well-typed, so it is settled. -/
theorem initial_wt_13 {P : Program} {P₀ : Proc}
    (hmain : Typed P.D VSet.empty Ctx.empty P.D.ext PCtx.empty P₀) (i₀ : Ident) :
    WT13 P P.D.ext (State13.initial P₀ i₀) := by
  have hT : ∀ {i t}, (State13.initial P₀ i₀).T i = some t → i = i₀ ∧ t = ⟨P₀, .run⟩ := by
    intro i t h
    have h' : setAt (fun _ => (none : Option Task)) i₀ (some ⟨P₀, .run⟩) i = some t := h
    by_cases e : i = i₀
    · subst e; rw [setAt_same] at h'; exact ⟨rfl, (Option.some.inj h').symm⟩
    · rw [setAt_other _ _ e] at h'; cases h'
  refine ⟨fun _ => PCtx.empty, ?_⟩
  exact
    { finΦ := ⟨[], fun _ h => absurd rfl h⟩
      finM := ⟨[], fun _ h => absurd rfl h⟩
      finT := ⟨[i₀], fun i h => by
        cases hi : (State13.initial P₀ i₀).T i with
        | none => exact absurd hi h
        | some t => rw [(hT hi).1]; exact List.mem_singleton_self _⟩
      finG := ⟨[], fun _ h => absurd rfl h⟩
      dom := fun n => ⟨fun h => Or.inr (Or.inr (Or.inr h)), by
        rintro (h | h | ⟨_, _, h, _⟩ | h)
        · exact absurd rfl h
        · exact absurd rfl h
        · cases h
        · exact h⟩
      disj := fun _ h => absurd rfl h
      agree := fun _ _ h => h
      store := fun _ _ h => by cases h
      mbox := fun _ _ h => by cases h
      grpTop := fun _ _ h => by cases h
      grpCap := fun _ _ h => by cases h
      grpOfTask := fun _ _ _ _ h => by cases h
      grpMarked := fun _ _ _ _ _ h => by cases h
      tasks := fun i t h => by
        obtain ⟨_, rfl⟩ := hT h
        exact ⟨⟨Ctx.empty, (fun _ _ _ h => by cases h), hmain⟩, trivial, (fun _ _ e => by cases e)⟩
      empty := fun _ _ _ => rfl
      pvar := fun _ _ => rfl
      taskOwn := fun _ _ _ h => by cases h
      msgOwn := fun _ ⟨_, _, _, h, _⟩ => by cases h
      grpOwn := fun _ ⟨_, _, h, _⟩ => by cases h
      owned := fun _ h => by cases h
      tt := fun _ _ _ _ h => absurd rfl h
      tm := fun _ _ h => absurd rfl h
      tg := fun _ _ h => absurd rfl h
      mg := fun _ ⟨_, _, _, h, _⟩ => by cases h
      mm := fun _ _ _ _ _ _ _ _ _ h => by cases h
      gg := fun _ _ _ _ h => by cases h
      grpMember := fun _ _ h => by cases h
      drained := fun _ _ h => by cases h }

/-- Every state that an execution of a well-typed program reaches is well-typed, so settled. -/
theorem initial_reach_wt_13 {P : Program} (hP : P.Ok) (hout : P.OutcomesTyped) {P₀ : Proc}
    (hmain : Typed P.D VSet.empty Ctx.empty P.D.ext PCtx.empty P₀) (i₀ : Ident) {S : State13}
    (hs : Star (fun A B => ∃ ℓ i, TStep13 P A ℓ i B) (State13.initial P₀ i₀) S) :
    ∃ Δ', P.D.ext.Le Δ' ∧ WT13 P Δ' S :=
  theorem1_13_star hP hout (initial_wt_13 hmain i₀) hs

end StreamLog
