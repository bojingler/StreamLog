/-
StreamLog v0.13.14, §3.3, §3.7: **tasks that sleep.**

A task sleeps (`AsleepAt`) if it waits and nothing wakes it. Such a task has no step (`AsleepAt.no_step`), and a suspended task without a step
sleeps (`suspended_asleep`). Whether it sleeps does not depend on names (`Iso.asleep`). So a state is at its end if and only if every state is
that is the same up to names (`AtEnd.ok_iso`, `AtEnd.dead_iso`).
-/
import StreamLog.Mates13
import StreamLog.Alike13
import StreamLog.Run

namespace StreamLog

section

variable {P : Program} {S S' : State13}

/-- A task that sleeps has no step. -/
theorem AsleepAt.no_step {i : Ident} {t : Task} (hi : S.T i = some t) (ha : AsleepAt S i t.st) : ¬ ∃ ℓ S', TStep13 P S ℓ i S' := by
  rintro ⟨ℓ, S', S'', hr, _⟩
  have get : ∀ {t'}, S.T i = some t' → AsleepAt S i t'.st := fun h => by rw [hi] at h; cases h; exact ha
  cases hr with
  | «local» ht _ hl =>
    have ha := (get ht).2
    cases hl with
    | wakeF hφ hne => exact hne (ha _ hφ)
    | wakeC hm hc => exact hc.elim (fun h => h (ha _ hm).1) (ha _ hm).2
    | wakeB hm hc => exact hc.elim (ha _ hm).1 (ha _ hm).2
    | _ => exact ha
  | done ht _ => exact (get ht).2
  | par ht _ _ _ _ => exact (get ht).2
  | spawn ht _ _ => exact (get ht).2
  | group ht _ _ _ => exact (get ht).2
  | error ht _ hr _ => have ha := (get ht).2; cases hr <;> exact ha
  | caught ht _ hr _ => have ha := (get ht).2; cases hr <;> exact ha
  | wakeDoomed ht _ hd => exact (get ht).1 hd
  | kill ht _ hd => exact (get ht).1 hd

/-- A suspended task without a step sleeps. -/
theorem suspended_asleep {i : Ident} {t : Task} (hi : S.T i = some t) (hs : t.st.Suspended) (hno : ¬ ∃ ℓ S', TStep13 P S ℓ i S') :
    AsleepAt S i t.st := by
  obtain ⟨Q, s⟩ := t
  have hd : ¬ Doomed S i := fun hd => hno (by
    cases s with
    | run => exact hs.elim
    | srch _ _ => exact hs.elim
    | waitf φ => exact ⟨_, _, _, .wakeDoomed hi (.inl ⟨φ, rfl⟩) hd, rfl⟩
    | waitc c => exact ⟨_, _, _, .wakeDoomed hi (.inr (.inl ⟨c, rfl⟩)) hd, rfl⟩
    | blk c => exact ⟨_, _, _, .wakeDoomed hi (.inr (.inr ⟨c, rfl⟩)) hd, rfl⟩)
  refine ⟨hd, ?_⟩
  cases s with
  | run => exact hs
  | srch _ _ => exact hs
  | waitf φ =>
    intro f hf
    refine Classical.byContradiction fun hne => hno ⟨_, _, _, .local hi hd (.wakeF hf hne), rfl⟩
  | waitc c =>
    intro mb hm
    exact ⟨Classical.byContradiction fun h => hno ⟨_, _, _, .local hi hd (.wakeC hm (.inl h)), rfl⟩,
      fun h => hno ⟨_, _, _, .local hi hd (.wakeC hm (.inr h)), rfl⟩⟩
  | blk c =>
    intro mb hm
    exact ⟨fun h => hno ⟨_, _, _, .local hi hd (.wakeB hm (.inl h)), rfl⟩,
      fun h => hno ⟨_, _, _, .local hi hd (.wakeB hm (.inr h)), rfl⟩⟩

/-- **Whether a task sleeps does not depend on names.** -/
theorem Iso.asleep {D : Decls} {d : Maps} (h : Iso D d S S') {i : Ident} {t t' : Task} (hi : S.T i = some t)
    (hi' : S'.T (d.π.f i) = some t') (ha : AsleepAt S i t.st) : AsleepAt S' (d.π.f i) t'.st := by
  obtain ⟨t₀, h₀, hs⟩ := h.T_some hi
  rw [hi'] at h₀; cases h₀
  refine ⟨fun hd => ha.1 ((h.doomed_iff hi).mp hd), ?_⟩
  have ha := ha.2
  obtain ⟨Q, s⟩ := t
  obtain ⟨Q', s'⟩ := t'
  obtain ⟨ρ, β, hn, hp, hst⟩ := hs
  cases s with
  | run => exact ha.elim
  | srch _ _ => exact ha.elim
  | waitf φ =>
    cases s' <;> first | exact hst.elim | skip
    rename_i φ'
    cases (show φ' = d.ν.f φ from hst)
    intro f hf
    rw [h.Φ] at hf
    obtain ⟨f₀, hf₀, rfl⟩ := Option.map_eq_some_iff.mp hf
    rw [ha _ hf₀]; rfl
  | waitc c =>
    cases s' <;> first | exact hst.elim | skip
    rename_i c'
    cases (show c' = d.ν.f c from hst)
    intro mb hm
    rw [h.M] at hm
    obtain ⟨mb₀, hm₀, rfl⟩ := Option.map_eq_some_iff.mp hm
    refine ⟨?_, fun hc => (ha _ hm₀).2 (h.closed_iff.mp hc)⟩
    show mb₀.q.map _ = []
    rw [(ha _ hm₀).1]; rfl
  | blk c =>
    cases s' <;> first | exact hst.elim | skip
    rename_i c'
    cases (show c' = d.ν.f c from hst)
    intro mb hm
    rw [h.M] at hm
    obtain ⟨mb₀, hm₀, rfl⟩ := Option.map_eq_some_iff.mp hm
    refine ⟨?_, fun hc => (ha _ hm₀).2 (h.abandoned_iff.mp hc)⟩
    show ¬ (mb₀.q.map _).length < mb₀.κ
    rw [List.length_map]; exact (ha _ hm₀).1

end

/-! ### Going on and failing -/

section

variable {P : Program} {S S' : State13} {Δ Δ' : NCtx} {Pis Pis' : Ident → PCtx} {d : Maps} {o : Name → Prop}

/-- What an `all` has collected is the same set in both states, without variables and names. -/
theorem collected_same {W : Proc} {Ξ : Stack} {A : List Term} {cls : Sym → List (List Var × Goal)} (hF : P.Fixed cls)
    (F : SearchFacts P Δ W Ξ A) {u t : Term} {p : PredSym} {ū : List Term} {Q : Proc} (e : W = .act (.all .dfs u t p ū) Q) {ρ ν : Ren}
    {s s' : Term} (hS : SetOf P (fun v => v ∈ A) s) (hS' : SetOf P (fun v => v ∈ A.map (Term.ren ρ ν)) s') :
    s' = s ∧ s.vars = [] ∧ s.names = [] := by
  obtain ⟨τ, hnf, hval, _⟩ := F.value u t p ū Q e
  have same : A.map (Term.ren ρ ν) = A := (List.map_congr_left (fun v hv => (hval v hv).ren_same hnf ρ ν)).trans (List.map_id A)
  rw [same] at hS'
  obtain ⟨o₁, o₂⟩ := (hF.order τ).strictTotalOn
  have hord : P.StrictTotalOn (fun v => v ∈ A) :=
    ⟨fun v w hv hw => o₁ v w (hval v hv) (hval w hw), fun v w hv hw => o₂ v w (hval v hv) (hval w hw)⟩
  refine ⟨SetOf.unique hord hS' hS, ?_⟩
  obtain ⟨ws, rfl, _, hws⟩ := hS
  have hw : ∀ w, w ∈ ws → w.vars = [] ∧ w.names = [] := fun w hw =>
    ⟨(hval w ((hws w).mp hw)).value, (hval w ((hws w).mp hw)).names_nameFree hnf⟩
  refine ⟨List.eq_nil_iff_forall_not_mem.mpr fun x hx => ?_, Term.namesL_nil_of (fun w hw' => (hw w hw').2)⟩
  obtain ⟨w, hw', hx⟩ := Term.mem_varsL.mp (show x ∈ Term.varsL ws from hx)
  rw [(hw w hw').1] at hx; cases hx

/-! What a renamed process has the form of, the process has. -/

theorem Proc.of_ren_unify {ρ β : Ren} {W : Proc} {a' b' : Term} {Q' : Proc} (h : .act (.unify a' b') Q' = W.ren ρ β) :
    ∃ a b Q, W = .act (.unify a b) Q := by
  cases W with
  | act a Q => cases a <;> first | exact ⟨_, _, _, rfl⟩ | cases h
  | _ => cases h

theorem Proc.of_ren_wait {ρ β : Ren} {W : Proc} {n : Name} {x' : Var} {Q' : Proc} (h : .act (.wait (.name n) x') Q' = W.ren ρ β) :
    ∃ φ x Q, W = .act (.wait (.name φ) x) Q := by
  cases W with
  | act a Q =>
    cases a with
    | wait k x => cases k <;> first | exact ⟨_, _, _, rfl⟩ | cases h
    | _ => cases h
  | _ => cases h

theorem Proc.of_ren_all {ρ β : Ren} {W : Proc} {kd : AllKind} {u' t' : Term} {p : Ref} {ū' : List Term} {Q' : Proc}
    (h : .act (.all kd u' t' (.user p) ū') Q' = W.ren ρ β) : ∃ kd u t p ū Q, W = .act (.all kd u t (.user p) ū) Q := by
  cases W with
  | act a Q =>
    cases a with
    | all kd u t p ū => cases p <;> first | exact ⟨_, _, _, _, _, _, rfl⟩ | cases h
    | _ => cases h
  | _ => cases h

theorem Proc.of_ren_on {ρ β : Ren} {W : Proc} {n : Name} {x' : Var} {ys' : List Var} {Q₁' Q₂' : Proc}
    (h : .on (.name n) x' ys' Q₁' Q₂' = W.ren ρ β) : ∃ k x ys Q₁ Q₂, W = .on (.name k) x ys Q₁ Q₂ := by
  cases W with
  | on k x ys Q₁ Q₂ => cases k <;> first | exact ⟨_, _, _, _, _, rfl⟩ | cases h
  | _ => cases h

/-- **Only a send can go two ways**: if a task goes on in one of two states that are the same up to names, and fails in the other, it is at a
send (to a channel that nobody can receive from, but that somebody still names; R-SEND and R-SEND-GONE). -/
theorem Twins'.only_send (H : Twins' P Δ Δ' S S' Pis Pis' d) {cls : Sym → List (List Var × Goal)} (hF : P.Fixed cls) {i : Ident}
    {t t' t₂ : Task} {ℓ : Label13} {Φ : FStore} {M : Name → Option MBox} {e : Err} (hi : S.T i = some t) (ht : t.Same d.ν t')
    (h₁ : LStep13 P S o t ℓ Φ M t₂) (hin : ∀ c v, ℓ ≠ .inp c v) (h₂ : Raises13 P S' t' e) :
    t.st = .run ∧ ∃ v, t.proc.sendView = some v := by
  obtain ⟨W, st⟩ := t
  obtain ⟨W', st'⟩ := t'
  have F : ∀ Ξ A, st = .srch Ξ A → SearchFacts P Δ W Ξ A := fun Ξ A e => by subst e; exact H.left.searchFacts H.ok hi
  obtain ⟨ρ, β, hβ, hp, hs⟩ := ht
  have hp : W' = W.ren ρ β := hp
  have hβ : ∀ n, n ∈ W.fn → β.f n = d.ν.f n := hβ
  have hs : st.Same ρ d.ν st' := hs
  have closed : ∀ {k c c' : Name} {mb mb' : MBox}, k ∈ W.fn → S.M c = some mb → mb.Base c k → S'.M c' = some mb' → mb'.Base c' (β.f k) →
      Closed S' c' → Closed S c ∧ mb'.q.length = mb.q.length ∧ mb'.mark = mb.mark := by
    intro k c c' mb mb' hk hc hb hc' hb' hcl
    rw [hβ k hk] at hb'
    obtain ⟨rfl, rfl⟩ := H.channel hc hb hc' hb'
    exact ⟨H.iso.closed_iff.mp hcl, List.length_map _, rfl⟩
  have recv : ∀ {Q : Proc} {k c : Name} {x : Var} {ys : List Var} {mb : MBox}, W.recvView = some (.name k, x, ys, Q) → S.M c = some mb →
      mb.Base c k → ∀ {Q' : Proc} {k' c' : Name} {x' : Var} {ys' : List Var} {mb' : MBox}, W'.recvView = some (.name k', x', ys', Q') →
      S'.M c' = some mb' → mb'.Base c' k' → Closed S' c' → mb'.q = [] → Closed S c ∧ mb.q = [] := by
    intro Q k c x ys mb hv hc hb Q' k' c' x' ys' mb' hv' hc' hb' hcl hq'
    rw [hp, Proc.recvView_ren₂, hv] at hv'
    cases hv'
    obtain ⟨h, hl, _⟩ := closed ((Proc.recvView_rest hv).1 k (by simp [Term.names])) hc hb hc' hb' hcl
    exact ⟨h, List.length_eq_zero_iff.mp (by rw [← hl, hq']; rfl)⟩
  have sv : ∀ {a}, W'.sendView = some a → ∃ v, W.sendView = some v := by
    intro a h
    rw [hp, Proc.sendView_ren₂] at h
    obtain ⟨v, hv, _⟩ := Option.map_eq_some_iff.mp h
    exact ⟨v, hv⟩
  have rv : ∀ {a}, W'.recvView = some a → ∃ v, W.recvView = some v := by
    intro a h
    rw [hp, Proc.recvView_ren₂] at h
    obtain ⟨v, hv, _⟩ := Option.map_eq_some_iff.mp h
    exact ⟨v, hv⟩
  cases st with
  | waitf _ | waitc _ | blk _ => cases st' <;> first | exact hs.elim | cases h₂
  | srch Ξ A =>
    exfalso
    cases st' with
    | run | waitf _ | waitc _ | blk _ => exact hs.elim
    | srch Ξ' A' =>
    obtain ⟨hΞ, rfl⟩ : Stack.Same d.ν Ξ Ξ' ∧ A' = A.map (Term.ren ρ d.ν) := hs
    have nil : Ξ' = [] → Ξ = [] := fun e => by subst e; cases Ξ with | nil => rfl | cons _ _ => exact hΞ.elim
    obtain ⟨_, _, _, h₁⟩ := LStep13.of_srch h₁
    cases h₂ with
    | onceNo =>
      cases nil rfl
      obtain ⟨a, Q, rfl⟩ : ∃ a Q, W = .act a Q := by cases W <;> first | exact ⟨_, _, rfl⟩ | cases hp
      rcases h₁ with ⟨_, h, _⟩ | ⟨_, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ |
        ⟨_, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, h, _⟩
      · exact h.not_nil
      all_goals cases h
      all_goals cases hp
    | allFail hS' hu =>
      cases nil rfl
      obtain ⟨a, Q, rfl⟩ : ∃ a Q, W = .act a Q := by cases W <;> first | exact ⟨_, _, rfl⟩ | cases hp
      rcases h₁ with ⟨_, h, _⟩ | ⟨_, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ |
        ⟨_, _, _, _, _, _, _, _, h, h', _⟩ | ⟨u, t, p, ū, Q', s, θ, h, _, hS, hθ, _⟩
      · exact h.not_nil
      · cases h
      · cases h
      · cases h
      · cases h'
      · cases h
        cases hp
        obtain ⟨rfl, sv, sn⟩ := collected_same hF (F _ _ rfl) rfl hS hS'
        refine hu ?_
        have es : ∀ {s : Term}, s.vars = [] → s.names = [] → [s] = [s].map (Term.ren ρ β) := fun sv sn =>
          (Term.map_ren_same (by simp [Term.varsL, sv]) (fun n hn => by simp [Term.namesL, sn] at hn)).symm
        rw [es sv sn]
        exact Unifiable.ren₂.mpr hθ.unifiable
  | run =>
    cases st' <;> first | exact hs.elim | skip
    refine ⟨rfl, ?_⟩
    show ∃ v, W.sendView = some v
    cases h₂ with
    | sendGone hv => exact sv hv
    | @unifyFail a' b' Q' hu =>
      obtain ⟨a, b, Q, rfl⟩ := Proc.of_ren_unify hp
      cases hp
      cases h₁ with
      | unify hθ => exact (hu (Unifiable.ren₂ (ts := [_]) (us := [_]) |>.mpr hθ.unifiable)).elim
      | send hv | sendBlk hv | out hv => exact ⟨_, hv⟩
      | recv hv | recvEmpty hv | inp hv => cases hv
      | query hq => cases hq
    | @waitErr φ' x' Q' e' hφ =>
      obtain ⟨φ, x, Q, rfl⟩ := Proc.of_ren_wait hp
      cases hp
      have hφ : S'.Φ (β.f φ) = _ := hφ
      rw [hβ φ (by simp [Proc.fn, Action.names, Term.names]), H.iso.Φ] at hφ
      cases h₁ with
      | waitReady h => rw [h] at hφ; cases hφ
      | waitSusp h => rw [h] at hφ; cases hφ
      | send hv | sendBlk hv | out hv => exact ⟨_, hv⟩
      | recv hv | recvEmpty hv | inp hv => cases hv
      | query hq => cases hq
    | bulkFail hkd hS' hu =>
      obtain ⟨kd, u, t, p, ū, Q, rfl⟩ := Proc.of_ren_all hp
      cases hp
      cases h₁ with
      | bulkAll _ hS hθ =>
        obtain ⟨rfl, sv, sn⟩ := H.toTwins.bulkSet hF hi hS hS'
        refine (hu ?_).elim
        have es : ∀ {s : Term}, s.vars = [] → s.names = [] → [s] = [s].map (Term.ren ρ β) := fun sv sn =>
          (Term.map_ren_same (by simp [Term.varsL, sv]) (fun n hn => by simp [Term.namesL, sn] at hn)).symm
        rw [es sv sn]
        exact Unifiable.ren₂.mpr hθ.unifiable
      | send hv | sendBlk hv | out hv => exact ⟨_, hv⟩
      | recv hv | recvEmpty hv | inp hv => cases hv
      | query hq => cases hq; exact (hkd rfl).elim
    | recvEnd hv' hc' hb' hq' hcl _ | recvEndErr hv' hc' hb' hq' hcl _ =>
      obtain ⟨_, hr⟩ := rv hv'
      cases h₁ with
      | send hv | sendBlk hv | out hv => exact ⟨_, hv⟩
      | recv hv hc hb hqm =>
        have := (recv hv hc hb.base hv' hc' hb' hcl hq').2
        rw [hqm] at this; cases this
      | recvEmpty hv hc hb _ hn => exact (hn (recv hv hc hb hv' hc' hb' hcl hq').1).elim
      | inp => exact (hin _ _ rfl).elim
      | query hq => exact (hq.no_recv hr).elim
      | _ => cases hr
    | @onErr k' c' x' ys' Q₁' Q₂' mb' e' hc' hb' hq' hcl hm' =>
      obtain ⟨k, x, ys, Q₁, Q₂, rfl⟩ := Proc.of_ren_on hp
      cases hp
      have hk : k ∈ (Proc.on (.name k) x ys Q₁ Q₂).fn := by simp [Proc.fn, Term.names]
      cases h₁ with
      | onRecv hc hb hqm =>
        have hl := (closed hk hc hb.base hc' hb' hcl).2.1
        rw [hq', hqm] at hl; cases hl
      | onEmpty hc hb _ hn => exact (hn (closed hk hc hb hc' hb' hcl).1).elim
      | onEnd hc hb _ _ hm => rw [(closed hk hc hb hc' hb' hcl).2.2, hm] at hm'; cases hm'
      | onIn => exact (hin _ _ rfl).elim
      | send hv | sendBlk hv | out hv => exact ⟨_, hv⟩
      | recv hv | recvEmpty hv | inp hv => cases hv
      | query hq => cases hq

end

/-! ### The computed send misses neither way -/

section

variable {P : Program} {S : State13} {F : FState} {Δ Δ' : NCtx} {Pis Pis' : Ident → PCtx} {d : Maps} {o : Name → Prop}

/-- Where a name belongs to one channel only, `baseF` finds it. -/
theorem FState.baseF_complete {k c : Name} {mb : MBox} (hc : F.den.M c = some mb) (hk : mb.Base c k)
    (hu : ∀ c' mb', F.den.M c' = some mb' → mb'.Base c' k → c' = c) : F.baseF k = some (c, mb) := by
  have hc' : F.M.lookup c = some mb := hc
  cases e : F.baseF k with
  | some p =>
    obtain ⟨c', mb'⟩ := p
    obtain ⟨h₁, h₂⟩ := FState.baseF_sound e
    cases hu c' mb' h₁ h₂
    rw [hc] at h₁; cases h₁; rfl
  | none =>
    exfalso
    unfold FState.baseF at e
    split at e
    · cases e
    · rename_i hn
      rcases hk with rfl | ⟨cp, cm, he, hk⟩
      · rw [hc'] at hn; cases hn
      · have := List.filterMap_eq_nil_iff.mp (List.head?_eq_none_iff.mp e) c (key_of_lookup hc')
        simp only [hc', he, hk, ite_true] at this
        cases this

theorem futs_map : ∀ φs : List Name, futs (φs.map Cap.fut) = some φs
  | [] => rfl
  | φ :: φs => by simp only [List.map_cons, futs, futs_map φs, Option.map_some]

theorem sendPosB_complete {c k : Name} {mb : MBox} (h : mb.SendPos c k) : sendPosB c k mb = true := by
  unfold sendPosB
  rcases h with rfl | ⟨cm, h⟩
  · simp
  · simp [h]

/-- **If the send goes on in one state, it is computed in the other** (R-SEND, R-SEND-BLK, R-OUT). -/
theorem Twins'.send_computed (H : Twins' P Δ Δ' S F.den Pis Pis' d) {R : List Name} (hR : F.reachF = some R) {Q₀ Q : Proc} {k t : Term}
    {ws : List Cap} {ρ β : Ren} (hβ : ∀ n, n ∈ Q₀.fn → β.f n = d.ν.f n) (hv : Q₀.sendView = some (k, t, ws, Q)) {ℓ : Label13} {Φ : FStore}
    {M : Name → Option MBox} {t₂ : Task} (h : LStep13 P S o ⟨Q₀, .run⟩ ℓ Φ M t₂) :
    sendF P F R (Q₀.ren ρ β) (k.ren ρ β) (t.ren ρ β) (ws.map (Cap.ren ρ β)) (Q.ren ρ β) ≠ none := by
  obtain ⟨n₁, _, _, _⟩ := Proc.sendView_rest hv
  have val : t.vars = [] → (t.ren ρ β).vars = [] := fun e => by rw [Term.vars_ren, e]; rfl
  have base : ∀ {kn c : Name} {mb : MBox}, k = .name kn → S.M c = some mb → mb.Base c kn →
      F.baseF (β.f kn) = some (d.ν.f c, mb.ren d.ν) := by
    intro kn c mb e hc hk
    have hn : β.f kn = d.ν.f kn := hβ kn (n₁ kn (by rw [e]; simp [Term.names]))
    rw [hn]
    exact FState.baseF_complete (H.iso.M_some hc) hk.ren (fun c' mb' hc' hk' => (H.channel hc hk hc' hk').1)
  cases h with
  | @send _ _ kn c _ _ φs mb hv' hc hk hr hnp hg hw =>
    rw [hv] at hv'; cases hv'
    have hb := base rfl hc hk.base
    have hn : β.f kn = d.ν.f kn := hβ kn (n₁ kn (by simp [Term.names]))
    have hpos : sendPosB (d.ν.f c) (β.f kn) (mb.ren d.ν) = true := by
      rw [hn]
      refine sendPosB_complete ?_
      rcases hk with rfl | ⟨cm, h⟩
      · exact .inl rfl
      · exact .inr ⟨d.ν.f cm, ends_ren h⟩
    have hpl : F.plainF (d.ν.f c) = false := by
      cases e : F.plainF (d.ν.f c) with
      | false => rfl
      | true => exact absurd (H.iso.plainlyAbandoned_iff.mp ((FState.plainF_iff F _).mp e)) hnp
    have hlen : (mb.ren d.ν).q.length < (mb.ren d.ν).κ := by
      show (mb.q.map _).length < mb.κ
      rw [List.length_map]; exact hr
    subst hw
    simp only [sendF, Term.ren, hb, ite_eq_left hlen, ite_eq_left (And.intro hpos (And.intro hpl (val hg))), Cap.map_fut_ren, futs_map, Option.map_some]
    exact fun e => by cases e
  | @sendBlk _ _ kn c _ _ mb hv' hc hk hr hna =>
    rw [hv] at hv'; cases hv'
    have hb := base rfl hc hk
    have hlen : (mb.ren d.ν).q.length = (mb.ren d.ν).κ := by
      show (mb.q.map _).length = mb.κ
      rw [List.length_map]; exact hr
    have hab : F.abandonedF R (d.ν.f c) = false := by
      cases e : F.abandonedF R (d.ν.f c) with
      | false => rfl
      | true => exact absurd (H.iso.abandoned_iff.mp ((FState.abandonedF_iff hR _).mp e)) hna
    have hnl : ¬ (mb.ren d.ν).q.length < (mb.ren d.ν).κ := by omega
    simp only [sendF, Term.ren, hb, ite_eq_right hnl, ite_eq_left (And.intro hlen hab)]
    exact fun e => by cases e
  | @out _ _ c _ hv' he hg =>
    rw [hv] at hv'; cases hv'
    have hn : β.f c = d.ν.f c := hβ c (n₁ c (by simp [Term.names]))
    have hx : β.f c = c := hn.trans (H.iso.ext c he)
    have hb : F.baseF c = none := by
      cases e : F.baseF c with
      | none => rfl
      | some p =>
        obtain ⟨h₁, h₂⟩ := FState.baseF_sound (show F.baseF c = some (p.1, p.2) from e)
        exact absurd (base_not_ext H.ok H.right h₁ h₂) he
    have hs : (P.D.ext c).isSome = true := Option.isSome_iff_ne_none.mpr he
    simp only [sendF, Term.ren, hx, hb, hs, List.map_nil, val hg, and_self, ite_true]
    exact fun e => by cases e
  | recv hr | recvEmpty hr | inp hr => exact (Proc.views_apart hv hr).elim
  | query hq => exact (hq.no_send hv).elim
  | _ => cases hv

/-- **If the send fails in one state, this is computed in the other** (R-SEND-GONE). -/
theorem Twins'.gone_computed (H : Twins' P Δ Δ' S F.den Pis Pis' d) {R : List Name} (hR : F.reachF = some R) {Q₀ Q : Proc} {k t : Term}
    {ws : List Cap} {ρ β : Ren} (hβ : ∀ n, n ∈ Q₀.fn → β.f n = d.ν.f n) (hv : Q₀.sendView = some (k, t, ws, Q)) {e : Err}
    (h : Raises13 P S ⟨Q₀, .run⟩ e) : goneF F R (k.ren ρ β) = some .closed := by
  obtain ⟨n₁, _, _, _⟩ := Proc.sendView_rest hv
  cases h with
  | @sendGone _ _ kn c _ _ mb hv' hc hk ha =>
    rw [hv] at hv'; cases hv'
    have hn : β.f kn = d.ν.f kn := hβ kn (n₁ kn (by simp [Term.names]))
    have hb : F.baseF (β.f kn) = some (d.ν.f c, mb.ren d.ν) := by
      rw [hn]
      exact FState.baseF_complete (H.iso.M_some hc) hk.ren (fun c' mb' hc' hk' => (H.channel hc hk hc' hk').1)
    have hab : F.abandonedF R (d.ν.f c) = true := (FState.abandonedF_iff hR _).mpr (H.iso.abandoned_iff.mpr ha)
    simp only [goneF, Term.ren, hb, hab, ite_true]
  | recvEnd hr | recvEndErr hr => exact (Proc.views_apart hv hr).elim
  | _ => cases hv

end

end StreamLog
