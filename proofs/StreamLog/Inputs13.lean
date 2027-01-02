/-
StreamLog v0.13.14, §3.2, §4.4: **an environment that gives inputs in a known order.**

`Fed` is an execution in which the environment gives the values of a list, one after the other. Either each may come whenever a task listens
(`early`), which the specification allows, or only when the program can do nothing without it, and a value that no task listens for is left out
then. The second is how `streamlog run` and `streamlog ref explore` read the lines of their input. In the first way the executions are those of
the rules whose inputs are a beginning of the list (`fed_early`); in both they are executions of the rules (`Fed.steps`).

With the same input, a task that listens goes on alike in two states that are the same up to names (`Twins'.input`).
-/
import StreamLog.Asleep13

namespace StreamLog

section

variable {P : Program} {S S' : State13} {Δ Δ' : NCtx} {Pis Pis' : Ident → PCtx} {d : Maps}

/-- **Whether a task listens does not depend on names.** -/
theorem Iso.listens {D : Decls} (h : Iso D d S S') {i : Ident} {t t' : Task} {c : Name} (hi : S.T i = some t)
    (hi' : S'.T (d.π.f i) = some t') (hl : Listens D S i t c) : Listens D S' (d.π.f i) t' c := by
  obtain ⟨t₀, h₀, hs⟩ := h.T_some hi
  rw [hi'] at h₀; cases h₀
  obtain ⟨Q, s⟩ := t
  obtain ⟨Q', s'⟩ := t'
  obtain ⟨ρ, β, hβ, hp, hst⟩ := hs
  have hs : s = .run := hl.run
  subst hs
  have hQ : Q' = Q.ren ρ β := hp
  have hh : Q.hears = some c := hl.hears
  refine ⟨fun hd => hl.free ((h.doomed_iff hi).mp hd), ?_, ?_, hl.ext⟩
  · cases s' <;> first | exact hst.elim | rfl
  · show Q'.hears = some c
    rw [hQ, Proc.hears_ren, hh]
    exact congrArg some ((hβ c (Proc.hears_fn hh)).trans (h.ext c hl.ext))

theorem Iso.listens_iff {D : Decls} (h : Iso D d S S') {i : Ident} {t t' : Task} {c : Name} (hi : S.T i = some t)
    (hi' : S'.T (d.π.f i) = some t') : Listens D S' (d.π.f i) t' c ↔ Listens D S i t c := by
  refine ⟨fun hl => ?_, h.listens hi hi'⟩
  have hb : d.inv.π.f (d.π.f i) = i := d.π.gf i
  have := h.symm.listens hi' (t' := t) (by rw [hb]; exact hi) hl
  rw [hb] at this; exact this

/-- What an input does to its task. -/
theorem LStep13.of_inp {o : Name → Prop} {t t₁ : Task} {c : Name} {v : Term} {Φ : FStore} {M : Name → Option MBox}
    (h : LStep13 P S o t (.inp c v) Φ M t₁) : Φ = S.Φ ∧ M = S.M ∧ t.st = .run ∧
      ∃ x Q, t₁ = ⟨Q.subst (Subst.single x v), .run⟩ ∧
        (t.proc.recvView = some (.name c, x, [], Q) ∨ ∃ Q₂, t.proc = .on (.name c) x [] Q Q₂) := by
  cases h with
  | inp hv => exact ⟨rfl, rfl, rfl, _, _, rfl, .inl hv⟩
  | onIn => exact ⟨rfl, rfl, rfl, _, _, rfl, .inr ⟨_, rfl⟩⟩

/-- **The same input leads to the same state**, up to names. -/
theorem Twins'.input (H : Twins' P Δ Δ' S S' Pis Pis' d) {c : Name} {v : Term} {i : Ident} {U U' : State13} (h₁ : TStep13 P S (.inp c v) i U)
    (h₂ : TStep13 P S' (.inp c v) (d.π.f i) U') : ∃ d' : Maps, Iso P.D d' U U' := by
  obtain ⟨V, hr, rfl⟩ := h₁
  obtain ⟨V', hr', rfl⟩ := h₂
  obtain ⟨_, _, _, hw⟩ := rule13_preserves H.ok H.left hr
  refine ⟨d, Iso.settle ?_ hw.capsApart⟩
  cases hr with
  | @«local» _ t _ _ _ t₁ hi _ hl =>
    cases hr' with
    | @«local» _ t' _ _ _ t₂ hi' _ hl' =>
      obtain ⟨t₀, h₀, hs⟩ := H.iso.T_some hi
      rw [hi'] at h₀; cases h₀
      have back : ∀ {t₁' t₂' : Task}, t₁'.Same d.ν t₂' → Iso P.D d { S with Φ := S.Φ, M := S.M, T := setAt S.T i (some t₁') }
          { S' with Φ := S'.Φ, M := S'.M, T := setAt S'.T (d.π.f i) (some t₂') } := fun hs => by
        refine ⟨H.iso.ext, H.iso.Φ, H.iso.M, setAt_rel H.iso.T i (.some hs), H.iso.G, fun n hn => H.iso.grp n fun e => ?_⟩
        have hn : setAt S.T i (some _) n ≠ none := hn
        by_cases h : n = i
        · subst h; rw [hi] at e; cases e
        · rw [setAt_other _ _ h] at hn; exact hn e
      have val : ∀ {τ}, HasTy P.D NCtx.empty Ctx.empty v τ → v.vars = [] ∧ v.names = [] ∧ v.ren Ren.id d.ν = v := fun ht => by
        have h₁ : v.vars = [] := ht.value
        have h₂ := ht.names_nil
        refine ⟨h₁, h₂, ?_⟩
        rw [Term.ren_congr₂ (ρ' := Ren.id) (ν' := Ren.id) v (fun _ _ => rfl) (fun n hn => by rw [h₂] at hn; cases hn), Term.ren_id]
      obtain ⟨ρ, β, hβ, hp, hst⟩ := hs
      obtain ⟨Q', s'⟩ := t'
      have next : ∀ {Q₀ Q : Proc} {x : Var} {τ}, HasTy P.D NCtx.empty Ctx.empty v τ → (∀ n, n ∈ Q₀.fn → β.f n = d.ν.f n) →
          (∀ n, n ∈ Q.fn → n ∈ Q₀.fn) →
          Task.Same d.ν ⟨Q.subst (Subst.single x v), .run⟩ ⟨(Q.ren ρ β).subst (Subst.single (ρ.f x) v), .run⟩ := by
        intro Q₀ Q x τ ht hβ hn
        obtain ⟨h₁, h₂, h₃⟩ := val ht
        have e := Proc.subst_value (ρ := ρ) (β := β) (ν := d.ν) (x := x) Q h₁ (fun n hn => by rw [h₂] at hn; cases hn)
        rw [h₃] at e
        rw [e]
        refine Proc.Same.task ⟨ρ, β, fun n hn' => ?_, rfl⟩
        rcases Proc.fn_subst _ _ hn' with h | ⟨y, u, hy, hu⟩
        · exact hβ n (hn n h)
        · exfalso
          unfold Subst.single at hy
          split at hy
          · cases hy; rw [h₂] at hu; cases hu
          · cases hy
      obtain ⟨⟨u, hu, hl₀⟩, τ, he, ht⟩ := TStep13.listens (i := i) ⟨_, .local hi ‹_› hl, rfl⟩
      have hc : β.f c = c := by
        rw [hi] at hu; cases hu
        exact (hβ c (Proc.hears_fn hl₀.hears)).trans (H.iso.ext c hl₀.ext)
      obtain ⟨rfl, rfl, hrun, x, Q₁, rfl, hQ⟩ := hl.of_inp
      obtain ⟨rfl, rfl, _, x', Q₁', rfl, hQ'⟩ := hl'.of_inp
      have hp : Q' = t.proc.ren ρ β := hp
      subst hp
      refine back ?_
      rcases hQ with hv | ⟨Q₂, e⟩
      · have hv' : (t.proc.ren ρ β).recvView = some (.name c, ρ.f x, [], Q₁.ren ρ β) := by
          rw [Proc.recvView_ren₂, hv]; exact congrArg (fun k => some (Term.name k, ρ.f x, [], Q₁.ren ρ β)) hc
        rcases hQ' with hv'' | ⟨Q₂', e'⟩
        · rw [hv'] at hv''; cases hv''
          exact next ht hβ (Proc.recvView_rest hv).2
        · have e' : t.proc.ren ρ β = _ := e'
          rw [e'] at hv'; cases hv'
      · have e₂ : t.proc.ren ρ β = .on (.name (β.f c)) (ρ.f x) [] (Q₁.ren ρ β) (Q₂.ren ρ β) := by rw [e]; rfl
        rcases hQ' with hv'' | ⟨Q₂', e'⟩
        · have hv'' : (t.proc.ren ρ β).recvView = _ := hv''
          rw [e₂] at hv''; cases hv''
        · have e' : t.proc.ren ρ β = _ := e'
          rw [e₂, hc] at e'; cases e'
          exact next ht hβ (fun n hn => by rw [e]; simp [Proc.fn, hn])

end

/-! ### An environment with a script -/

/-- **An execution in which the environment gives the values of a list in their order**: from `S`, with the values `w` still to come, to `S'`,
with `w'` left. If `early`, a value may come whenever a task listens; otherwise only when the program can do nothing without it, and then a
value that no task takes is left out. -/
inductive Fed (P : Program) (early : Bool) : State13 → List (Name × Term) → List Label13 → State13 → List (Name × Term) → Prop where
  | nil {S : State13} {w : List (Name × Term)} : Fed P early S w [] S w
  /-- the program goes on by itself -/
  | own {S S₁ S' : State13} {w w' : List (Name × Term)} {ℓ : Label13} {ls : List Label13} :
      Step13 P S ℓ (some S₁) → (∀ c v, ℓ ≠ .inp c v) → Fed P early S₁ w ls S' w' → Fed P early S w (ℓ :: ls) S' w'
  /-- a task takes the next value -/
  | give {S S₁ S' : State13} {w w' : List (Name × Term)} {c : Name} {v : Term} {ls : List Label13} :
      early = true ∨ AtEnd P S .waits → Step13 P S (.inp c v) (some S₁) → Fed P early S₁ w ls S' w' →
      Fed P early S ((c, v) :: w) (.inp c v :: ls) S' w'
  /-- no task takes it -/
  | skip {S S' : State13} {w w' : List (Name × Term)} {c : Name} {v : Term} {ls : List Label13} :
      early = false → AtEnd P S .waits → (¬ ∃ U, Step13 P S (.inp c v) (some U)) → Fed P early S w ls S' w' →
      Fed P early S ((c, v) :: w) ls S' w'

/-- The values that come in. -/
def inputs : List Label13 → List (Name × Term)
  | [] => []
  | .inp c v :: ls => (c, v) :: inputs ls
  | _ :: ls => inputs ls

theorem inputs_other {ℓ : Label13} (hn : ∀ c v, ℓ ≠ .inp c v) (ls : List Label13) : inputs (ℓ :: ls) = inputs ls := by
  cases ℓ <;> first | rfl | exact (hn _ _ rfl).elim

theorem inputs_visible : ∀ ls : List Label13, inputs (ls.filter Label13.visible) = inputs ls
  | [] => rfl
  | ℓ :: ls => by
    have ih := inputs_visible ls
    cases ℓ <;> simp only [List.filter, Label13.visible, inputs, ih]

/-- `trace` and then `e` is the trace of an execution with these inputs. One that waits has to have been given all of them, unless they
may come early: then the environment may stop at any time. -/
def IsFedTrace (P : Program) (P₀ : Proc) (early : Bool) (w : List (Name × Term)) (trace : List Label13) (e : End) : Prop :=
  ∃ ls S w', Fed P early (State13.initial P₀ 0) w ls S w' ∧ AtEnd P S e ∧ (early = false → e = .waits → w' = []) ∧
    ls.filter Label13.visible = trace

section

variable {P : Program} {early : Bool} {S S' S₁ : State13} {w w' w₁ : List (Name × Term)} {ls ls' : List Label13}

theorem Fed.append (h : Fed P early S w ls S₁ w₁) (h' : Fed P early S₁ w₁ ls' S' w') : Fed P early S w (ls ++ ls') S' w' := by
  induction h with
  | nil => exact h'
  | own h hn _ ih => exact .own h hn (ih h')
  | give hq h _ ih => exact .give hq h (ih h')
  | skip he hq hn _ ih => exact .skip he hq hn (ih h')

/-- It is an execution of the rules. -/
theorem Fed.steps (h : Fed P early S w ls S' w') : Steps13 P S ls S' := by
  induction h with
  | nil => exact .nil
  | own h _ _ ih => exact .cons h ih
  | give _ h _ ih => exact .cons h ih
  | skip _ _ _ _ ih => exact ih

theorem IsFedTrace.isTrace {P₀ : Proc} {T : List Label13} {e : End} (h : IsFedTrace P P₀ early w T e) : IsTrace P P₀ T e := by
  obtain ⟨ls, S, w', h, he, _, hT⟩ := h
  exact ⟨ls, S, h.steps, he, hT⟩

/-- **If the values may come early, the executions are those of the rules whose inputs are the first ones of the list.** -/
theorem fed_early : Fed P true S w ls S' w' ↔ Steps13 P S ls S' ∧ inputs ls ++ w' = w := by
  constructor
  · intro h
    refine ⟨h.steps, ?_⟩
    generalize e : true = early at h
    induction h with
    | nil => rfl
    | own _ hn _ ih => rw [inputs_other hn]; exact ih
    | give _ _ _ ih => exact congrArg (_ :: ·) ih
    | skip he => rw [he] at e; cases e
  · rintro ⟨h, e⟩
    induction h generalizing w with
    | nil => subst e; exact .nil
    | @cons _ _ _ ℓ ls h _ ih =>
      by_cases hn : ∃ c v, ℓ = .inp c v
      · obtain ⟨c, v, rfl⟩ := hn
        subst e
        exact .give (.inl rfl) h (ih rfl)
      · have hn : ∀ c v, ℓ ≠ .inp c v := fun c v e => hn ⟨c, v, e⟩
        rw [inputs_other hn] at e
        exact .own h hn (ih e)

/-- So their traces are those of the specification, of which the inputs are the first ones of the list. -/
theorem isFedTrace_early {P₀ : Proc} {T : List Label13} {e : End} : IsFedTrace P P₀ true w T e ↔ IsTrace P P₀ T e ∧ inputs T <+: w := by
  constructor
  · rintro ⟨ls, S, w', h, he, _, rfl⟩
    obtain ⟨hs, hi⟩ := fed_early.mp h
    exact ⟨⟨ls, S, hs, he, rfl⟩, ⟨w', by rw [inputs_visible]; exact hi⟩⟩
  · rintro ⟨⟨ls, S, hs, he, rfl⟩, ⟨w', hi⟩⟩
    rw [inputs_visible] at hi
    exact ⟨ls, S, w', fed_early.mpr ⟨hs, hi⟩, he, fun h => (by cases h), rfl⟩

end

end StreamLog
