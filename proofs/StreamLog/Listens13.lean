/-
StreamLog v0.13.14, §3.2, §4.4: **tasks that wait for the environment.**

A task listens (`Listens`) if it is at a receive from a channel of `Ext` and its group has no mark. Then its steps are the inputs from this
channel, one for each value of the channel's type (`Listens.only`, `Listens.takes`), and no other task takes an input (`TStep13.listens`). So a
state is quiescent (§4.4) if each of its tasks listens or sleeps, and one listens (`quiescent_of`).
-/
import StreamLog.Standing13
import StreamLog.Aggregates
import StreamLog.NamesOk13

namespace StreamLog

/-- The channel that the process is about to receive one value from: `c(x)`, or `on c(x) …`. -/
def Proc.hears : Proc → Option Name
  | .act (.recv (.name c) _) _ => some c
  | .recvc (.name c) _ [] _ => some c
  | .on (.name c) _ [] _ _ => some c
  | _ => none

theorem Proc.hears_view {Q : Proc} {c : Name} (h : Q.hears = some c) :
    (∃ x Q', Q.recvView = some (.name c, x, [], Q')) ∨ ∃ x Q₁ Q₂, Q = .on (.name c) x [] Q₁ Q₂ := by
  unfold Proc.hears at h
  split at h <;> cases h
  · exact .inl ⟨_, _, rfl⟩
  · exact .inl ⟨_, _, rfl⟩
  · exact .inr ⟨_, _, _, rfl⟩

theorem Proc.hears_of_view {Q Q' : Proc} {c : Name} {x : Var} (h : Q.recvView = some (.name c, x, [], Q')) : Q.hears = some c := by
  unfold Proc.recvView at h
  split at h <;> cases h <;> rfl

theorem Proc.hears_ren (ρ β : Ren) (Q : Proc) : (Q.ren ρ β).hears = Q.hears.map β.f := by
  cases Q with
  | act a Q =>
    cases a with
    | recv k x => cases k <;> rfl
    | _ => rfl
  | recvc k x ys Q => cases k <;> cases ys <;> rfl
  | on k x ys Q₁ Q₂ => cases k <;> cases ys <;> rfl
  | _ => rfl

theorem Proc.hears_fn {Q : Proc} {c : Name} (h : Q.hears = some c) : c ∈ Q.fn := by
  unfold Proc.hears at h
  split at h <;> cases h <;> simp [Proc.fn, Action.names, Term.names]

/-- The task is at a receive from the channel `c` of the environment, and its group has no mark. -/
structure Listens (D : Decls) (S : State13) (i : Ident) (t : Task) (c : Name) : Prop where
  free : ¬ Doomed S i
  run : t.st = .run
  hears : t.proc.hears = some c
  ext : D.ext c ≠ none

section

variable {P : Program} {S : State13}

theorem TStep13.actor {ℓ : Label13} {i : Ident} {U : State13} (h : TStep13 P S ℓ i U) : ∃ t, S.T i = some t := by
  obtain ⟨_, h, _⟩ := h
  cases h with
  | «local» hi | done hi | par hi | spawn hi | group hi | error hi | caught hi | wakeDoomed hi | kill hi => exact ⟨_, hi⟩

/-- **Only a task that listens takes an input**, and it is a value of the channel's type. -/
theorem TStep13.listens {c : Name} {v : Term} {i : Ident} {U : State13} (h : TStep13 P S (.inp c v) i U) :
    (∃ t, S.T i = some t ∧ Listens P.D S i t c) ∧ ∃ τ, P.D.ext c = some (.ch τ) ∧ HasTy P.D NCtx.empty Ctx.empty v τ := by
  obtain ⟨_, h, _⟩ := h
  cases h with
  | «local» hi hn hl =>
    cases hl with
    | inp hv he ht => exact ⟨⟨_, hi, hn, rfl, Proc.hears_of_view hv, by rw [he]; exact Option.some_ne_none _⟩, _, he, ht⟩
    | onIn he ht => exact ⟨⟨_, hi, hn, rfl, rfl, by rw [he]; exact Option.some_ne_none _⟩, _, he, ht⟩

/-- A task that listens takes every value of the channel's type. -/
theorem Listens.takes {i : Ident} {t : Task} {c : Name} (hi : S.T i = some t) (h : Listens P.D S i t c) {v : Term} {τ : Ty}
    (he : P.D.ext c = some (.ch τ)) (ht : HasTy P.D NCtx.empty Ctx.empty v τ) : ∃ U, TStep13 P S (.inp c v) i U := by
  obtain ⟨Q, s⟩ := t
  have hs : s = .run := h.run
  subst hs
  rcases Proc.hears_view h.hears with ⟨x, Q', hv⟩ | ⟨x, Q₁, Q₂, e⟩
  · exact ⟨_, _, .local hi h.free (.inp hv he ht), rfl⟩
  · have e : Q = _ := e
    subst e
    exact ⟨_, _, .local hi h.free (.onIn he ht), rfl⟩

/-- No channel of `Ext` is a channel of the state, or an end of one. -/
def State13.Inner (D : Decls) (S : State13) : Prop := ∀ c k mb, S.M c = some mb → mb.Base c k → D.ext k = none

theorem WTW13U.inner {Δ : NCtx} {Pis : Ident → PCtx} (hP : P.Ok) (h : WTW13U P Δ S Pis) : S.Inner P.D := by
  intro c k mb hm hk
  refine Classical.byContradiction fun hn => ?_
  obtain ⟨_, h₂, h₃⟩ := (h.namesOk hP).ext k hn
  rcases hk with rfl | hk
  · rw [hm] at h₂; cases h₂
  · exact h₃ ⟨c, mb, hm, hk⟩

/-- **The steps of a task that listens are inputs from its channel.** -/
theorem Listens.only (hb : S.Inner P.D) {i : Ident} {t : Task} {c : Name} (hi : S.T i = some t) (h : Listens P.D S i t c) {ℓ : Label13}
    {U : State13} (hs : TStep13 P S ℓ i U) : ∃ v, ℓ = .inp c v := by
  obtain ⟨Q, s⟩ := t
  have hs' : s = .run := h.run
  subst hs'
  have base : ∀ {c' mb}, S.M c' = some mb → mb.Base c' c → False := fun hm hk => h.ext (hb _ _ _ hm hk)
  have same : ∀ {t'}, S.T i = some t' → t' = ⟨Q, .run⟩ := fun h => by rw [hi] at h; exact (Option.some.inj h).symm
  obtain ⟨_, hr, _⟩ := hs
  have no : ∀ {e : Err}, ¬ Raises13 P S ⟨Q, .run⟩ e := by
    intro e hr
    rcases Proc.hears_view h.hears with ⟨x, Q', hv⟩ | ⟨x, Q₁, Q₂, e⟩
    · cases hr with
      | sendGone hv' => unfold Proc.sendView at hv'; split at hv' <;> cases hv' <;> cases hv
      | recvEnd hv' hm hk | recvEndErr hv' hm hk => rw [hv] at hv'; cases hv'; exact base hm hk
      | _ => cases hv
    · have e : Q = _ := e
      subst e
      cases hr with
      | sendGone hv' => cases hv'
      | recvEnd hv' | recvEndErr hv' => cases hv'
      | onErr hm hk => exact base hm hk
  cases hr with
  | «local» hi' _ hl =>
    cases same hi'
    rcases Proc.hears_view h.hears with ⟨x, Q', hv⟩ | ⟨x, Q₁, Q₂, e⟩
    · cases hl with
      | send hv' | sendBlk hv' | out hv' => unfold Proc.sendView at hv'; split at hv' <;> cases hv' <;> cases hv
      | recv hv' hm hk => rw [hv] at hv'; cases hv'; exact (base hm hk.base).elim
      | recvEmpty hv' hm hk => rw [hv] at hv'; cases hv'; exact (base hm hk).elim
      | inp hv' => rw [hv] at hv'; cases hv'; exact ⟨_, rfl⟩
      | query hq => cases hq <;> cases hv
      | _ => cases hv
    · have e : Q = _ := e
      subst e
      cases hl with
      | send hv' | sendBlk hv' | out hv' => cases hv'
      | recv hv' | recvEmpty hv' | inp hv' => cases hv'
      | onRecv hm hk => exact (base hm hk.base).elim
      | onEmpty hm hk | onEnd hm hk => exact (base hm hk).elim
      | onIn => exact ⟨_, rfl⟩
      | query hq => cases hq
  | error hi' _ hr => cases same hi'; exact (no hr).elim
  | caught hi' _ hr => cases same hi'; exact (no hr).elim
  | wakeDoomed _ _ hd | kill _ _ hd => exact (h.free hd).elim
  | done hi' | par hi' | spawn hi' | group hi' => have := h.hears; cases same hi'; cases this

theorem State13.Inner.renTasks {D : Decls} (h : S.Inner D) (f : Ident → Ren) : (S.renTasks f).Inner D := h

/-- Whether a task listens does not depend on the names of its `ν`-binders. -/
theorem listens_renTasks {D : Decls} {f : Ident → Ren} (hf : ∀ i t, S.T i = some t → ∀ n, n ∈ t.proc.fn → (f i).f n = n) {i : Ident} {t : Task}
    (hi : S.T i = some t) {c : Name} : Listens D (S.renTasks f) i ⟨t.proc.ren Ren.id (f i), t.st⟩ c ↔ Listens D S i t c := by
  have key : (t.proc.ren Ren.id (f i)).hears = some c ↔ t.proc.hears = some c := by
    rw [Proc.hears_ren]
    constructor
    · intro h
      obtain ⟨c', hc, e⟩ := Option.map_eq_some_iff.mp h
      rw [hf i t hi c' (Proc.hears_fn hc)] at e
      rw [← e]; exact hc
    · intro h
      rw [h]; exact congrArg some (hf i t hi c (Proc.hears_fn h))
  exact ⟨fun h => ⟨h.free, h.run, key.mp h.hears, h.ext⟩, fun h => ⟨h.free, h.run, key.mpr h.hears, h.ext⟩⟩

/-- `S` is **quiescent** (§4.4): it has a transition, and all its transitions are inputs. -/
def Quiescent (P : Program) (S : State13) : Prop := (∃ ℓ o, Step13 P S ℓ o) ∧ ∀ ℓ o, Step13 P S ℓ o → ∃ c v, ℓ = .inp c v

/-- A state is quiescent if each task listens or has no step, and one listens. -/
theorem quiescent_of (hb : S.Inner P.D) (hch : ∀ c σ, P.D.ext c = some σ → ∃ τ, σ = .ch τ) (hinh : ExtInhabited P)
    (hs : ∀ i t, S.T i = some t → (¬ ∃ ℓ S', TStep13 P S ℓ i S') ∨ ∃ c, Listens P.D S i t c)
    (he : ∃ i t c, S.T i = some t ∧ Listens P.D S i t c) : Quiescent P S := by
  obtain ⟨i, t, c, hi, hl⟩ := he
  have hstep : ∃ v U, TStep13 P S (.inp c v) i U := by
    obtain ⟨σ, hσ⟩ := Option.ne_none_iff_exists'.mp hl.ext
    obtain ⟨τ, rfl⟩ := hch c σ hσ
    obtain ⟨v, hv⟩ := hinh c τ hσ
    exact ⟨v, hl.takes hi hσ hv⟩
  refine ⟨?_, fun ℓ o h => ?_⟩
  · obtain ⟨v, U, h⟩ := hstep; exact ⟨_, _, .task h⟩
  · cases h with
    | @task _ j U h =>
      obtain ⟨u, hj⟩ := h.actor
      rcases hs j u hj with hn | ⟨c', hl'⟩
      · exact (hn ⟨_, _, h⟩).elim
      · obtain ⟨v, e'⟩ := hl'.only hb hj h; exact ⟨_, _, e'⟩
    | haltOk h => rw [h i] at hi; cases hi
    | haltDead _ h => obtain ⟨v, U, hv⟩ := hstep; exact (h ⟨_, _, _, hv⟩).elim

end

end StreamLog
