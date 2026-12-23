/-
StreamLog v0.13, §4.3, Corollary 1.1 for every execution: the lifting (L1)–(L3) for v0.13.

As `Lifting` for v0.12, whose lemmas about `▹` and about moving a tuple apart are used as they
are. The parts that name the rules are done again:

* `lstep13_body`, the converse of `bstep13_sound`: a step of the represented process is a step
  of the body, when the body is not `0` and returns; `tstep13_own`: so every step of the
  calling task is a step of the call without the freshness convention (`UOwnStep13`), or it
  removes the task (R-ERROR with `err` or `caught`, R-KILL);
* `UExec13.lift`: an execution prefix without the convention has a tracked one with
  re-representation (`RExec13`) through the same states;
* `corollary1_1_13_every`.

Settling and the marks of groups do not enter: re-representing the tuple leaves the state as it
is, so whether a channel is closed or a task doomed is the same on both sides.
-/
import StreamLog.Corollary11v13
import StreamLog.Lifting

namespace StreamLog

/-! ### The head of `B ▹ Q` for the forms of v0.13 -/

theorem Proc.sendView_unthread {B Q Y : Proc} {k t : Term} {ws : List Cap} (hB : B ≠ .nil)
    (h : (B ▹ Q).sendView = some (k, t, ws, Y)) :
    ∃ B₁, B.sendView = some (k, t, ws, B₁) ∧ Y = B₁ ▹ Q := by
  cases B with
  | nil => exact absurd rfl hB
  | act a B' =>
    cases a with
    | send k' t' =>
      simp only [Proc.thread, Proc.sendView, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨B', rfl, rfl⟩
    | sendc k' t' ws' =>
      simp only [Proc.thread, Proc.sendView, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨B', rfl, rfl⟩
    | _ => simp [Proc.thread, Proc.sendView] at h
  | _ => simp [Proc.thread, Proc.sendView] at h

theorem Proc.recvView_unthread {B Q Y : Proc} {k : Term} {x : Var} {ys : List Var}
    (hB : B ≠ .nil) (h : (B ▹ Q).recvView = some (k, x, ys, Y)) :
    ∃ B₁, B.recvView = some (k, x, ys, B₁) ∧ Y = B₁ ▹ Q := by
  cases B with
  | nil => exact absurd rfl hB
  | act a B' =>
    cases a with
    | recv k' x' =>
      simp only [Proc.thread, Proc.recvView, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨B', rfl, rfl⟩
    | _ => simp [Proc.thread, Proc.recvView] at h
  | recvc k' x' ys' B' =>
    simp only [Proc.thread, Proc.recvView, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact ⟨B', rfl, rfl⟩
  | _ => simp [Proc.thread, Proc.recvView] at h

theorem Proc.thread_eq_on {B Q Y₁ Y₂ : Proc} {k : Term} {x : Var} {ys : List Var}
    (hB : B ≠ .nil) (h : B ▹ Q = .on k x ys Y₁ Y₂) :
    ∃ B₁ B₂, B = .on k x ys B₁ B₂ ∧ Y₁ = B₁ ▹ Q ∧ Y₂ = B₂ ▹ Q := by
  cases B with
  | nil => exact absurd rfl hB
  | on k' x' ys' B₁ B₂ =>
    simp only [Proc.thread, Proc.on.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨B₁, B₂, rfl, rfl, rfl⟩
  | _ => simp [Proc.thread] at h

theorem Proc.thread_eq_newce {B Q Y : Proc} {c cp cm : Name} {τ : Ty} {κ : Nat}
    (hB : B ≠ .nil) (h : B ▹ Q = .newce c cp cm τ κ Y) :
    ∃ B₁, B = .newce c cp cm τ κ B₁ ∧ Y = B₁ ▹ Q := by
  cases B with
  | nil => exact absurd rfl hB
  | newce c' cp' cm' τ' κ' B₁ =>
    simp only [Proc.thread, Proc.newce.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨B₁, rfl, rfl⟩
  | _ => simp [Proc.thread] at h

/-- The variables a body step introduces are fresh for the body (R-EXISTS, R-PROC). -/
theorem BStep13.zs_fresh {P : Program} {S : State13} {others : Name → Prop}
    {B : Proc} {s : Status} {ℓ : Label13} {θ : Subst} {zs : List Var} {ns : List Name}
    {Φ' : FStore} {M' : Name → Option MBox} {T' : Task}
    (h : BStep13 P S others ⟨B, s⟩ ℓ θ zs ns Φ' M' T') : ∀ z, z ∈ zs → z ∉ B.vars := by
  cases h
  all_goals first
    | exact fun z hz => absurd hz List.not_mem_nil
    | skip
  · rename_i h₁ h₂
    intro z hz hm
    rw [List.mem_singleton.mp hz] at hm
    rcases List.mem_cons.mp hm with e | hm
    · exact h₁ e
    · exact h₂ hm
  · rename_i _ hfr _
    exact hfr

/-! ### A step of the represented process is a step of the body -/

/-- **The converse of `bstep13_sound`**: when the body `B` is not `0` and returns, a step of
`B ▹ Q` is a step of `B` that applies its substitution to `Q`, and the variables it introduces
are fresh for `Q`. -/
theorem lstep13_body {P : Program} {S : State13} {others : Name → Prop}
    {B Q R : Proc} {s s' : Status} {ℓ : Label13} {Φ' : FStore} {M' : Name → Option MBox}
    (h : LStep13 P S others ⟨B ▹ Q, s⟩ ℓ Φ' M' ⟨R, s'⟩) (hB : B ≠ .nil) (hret : B.Returns)
    (hbv : ∀ y, y ∈ B.bv → y ∉ Q.vars) (hpv : ∀ y, Cap.pvar y ∉ Q.fcaps) :
    ∃ θ zs ns B', BStep13 P S others ⟨B, s⟩ ℓ θ zs ns Φ' M' ⟨B', s'⟩ ∧
      R = B' ▹ Q.subst θ ∧ ∀ z, z ∈ zs → z ∉ Q.vars := by
  have none₀ : ∀ z : Var, z ∈ ([] : List Var) → z ∉ Q.vars := fun _ h => absurd h List.not_mem_nil
  have same : B ▹ Q = B ▹ Q.subst Subst.empty := thread_subst_empty B Q
  generalize hX : B ▹ Q = X at h
  cases h with
  | newc hu ho =>
    obtain ⟨B₁, rfl, rfl⟩ := Proc.thread_eq_newc hB hX
    exact ⟨_, _, _, _, .newc hu ho, thread_subst_empty B₁ Q, none₀⟩
  | newce h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ =>
    obtain ⟨B₁, rfl, rfl⟩ := Proc.thread_eq_newce hB hX
    exact ⟨_, _, _, _, .newce h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉, thread_subst_empty B₁ Q, none₀⟩
  | newf hu ho =>
    obtain ⟨B₁, rfl, rfl⟩ := Proc.thread_eq_newf hB hX
    exact ⟨_, _, _, _, .newf hu ho, thread_subst_empty B₁ Q, none₀⟩
  | @ex x τ Y x' h₁ h₂ =>
    obtain ⟨B₁, rfl, rfl⟩ := Proc.thread_eq_ex hB hX
    have hret₁ : B₁.Returns := hret
    refine ⟨_, _, _, _, .ex h₁ (fun hm => h₂ (Proc.vars_sub_thread Q B₁ hm)),
      Proc.thread_subst_gen Q B₁ _ (fun y hy => hbv y (List.mem_cons_of_mem x hy)), ?_⟩
    intro z hz hm
    rw [List.mem_singleton.mp hz] at hm
    exact h₂ (Proc.Returns.vars_thread hm B₁ hret₁)
  | unify hθ =>
    obtain ⟨B₁, rfl, rfl⟩ := Proc.thread_eq_act hB hX
    exact ⟨_, _, _, _, .unify hθ,
      Proc.thread_subst_gen Q B₁ _ (fun y hy => hbv y (by simp [Proc.bv, hy])), none₀⟩
  | send hv hc hp hl ha ht hw =>
    subst hX
    obtain ⟨B₁, hv', rfl⟩ := Proc.sendView_unthread hB hv
    exact ⟨_, _, _, _, .send hv' hc hp hl ha ht hw, thread_subst_empty B₁ Q, none₀⟩
  | sendBlk hv hc hp hl ha =>
    subst hX
    obtain ⟨B₁, hv', _⟩ := Proc.sendView_unthread hB hv
    exact ⟨_, _, _, _, .sendBlk hv' hc hp hl ha, same, none₀⟩
  | out hv he ht =>
    subst hX
    obtain ⟨B₁, hv', rfl⟩ := Proc.sendView_unthread hB hv
    exact ⟨_, _, _, _, .out hv' he ht, thread_subst_empty B₁ Q, none₀⟩
  | recv hv hc hp hq =>
    subst hX
    obtain ⟨B₁, hv', rfl⟩ := Proc.recvView_unthread hB hv
    exact ⟨_, _, _, _, .recv hv' hc hp hq,
      recvCont_thread (fun y hy => hbv y (Proc.recvView_bv hv' hy)) hpv, none₀⟩
  | recvEmpty hv hc hp hq hcl =>
    subst hX
    obtain ⟨B₁, hv', _⟩ := Proc.recvView_unthread hB hv
    exact ⟨_, _, _, _, .recvEmpty hv' hc hp hq hcl, same, none₀⟩
  | inp hv he ht =>
    subst hX
    obtain ⟨B₁, hv', rfl⟩ := Proc.recvView_unthread hB hv
    exact ⟨_, _, _, _, .inp hv' he ht,
      Proc.thread_subst_gen Q B₁ _ (fun y hy => hbv y (Proc.recvView_bv hv' hy)), none₀⟩
  | onRecv hc hp hq =>
    obtain ⟨B₁, B₂, rfl, rfl, rfl⟩ := Proc.thread_eq_on hB hX
    exact ⟨_, _, _, _, .onRecv hc hp hq,
      recvCont_thread (fun y hy => hbv y (by simp [Proc.bv, hy])) hpv, none₀⟩
  | onEmpty hc hp hq hcl =>
    obtain ⟨B₁, B₂, rfl, rfl, rfl⟩ := Proc.thread_eq_on hB hX
    exact ⟨_, _, _, _, .onEmpty hc hp hq hcl, (by rw [Proc.subst_empty]; rfl), none₀⟩
  | onEnd hc hp hq hcl hm =>
    obtain ⟨B₁, B₂, rfl, rfl, rfl⟩ := Proc.thread_eq_on hB hX
    exact ⟨_, _, _, _, .onEnd hc hp hq hcl hm, thread_subst_empty B₂ Q, none₀⟩
  | onIn he ht =>
    obtain ⟨B₁, B₂, rfl, rfl, rfl⟩ := Proc.thread_eq_on hB hX
    exact ⟨_, _, _, _, .onIn he ht,
      Proc.thread_subst_gen Q B₁ _ (fun y hy => hbv y (by simp [Proc.bv, hy])), none₀⟩
  | bind hφ hv =>
    obtain ⟨B₁, rfl, rfl⟩ := Proc.thread_eq_act hB hX
    exact ⟨_, _, _, _, .bind hφ hv, thread_subst_empty B₁ Q, none₀⟩
  | waitReady hφ =>
    obtain ⟨B₁, rfl, rfl⟩ := Proc.thread_eq_act hB hX
    exact ⟨_, _, _, _, .waitReady hφ,
      Proc.thread_subst_gen Q B₁ _ (fun y hy => hbv y (by simp [Proc.bv, hy])), none₀⟩
  | waitSusp hφ =>
    obtain ⟨B₁, rfl, rfl⟩ := Proc.thread_eq_act hB hX
    exact ⟨_, _, _, _, .waitSusp hφ, (by rw [Proc.subst_empty]; rfl), none₀⟩
  | wakeF hφ hf =>
    subst hX
    exact ⟨_, _, _, _, .wakeF hφ hf, same, none₀⟩
  | wakeC hc hq =>
    subst hX
    exact ⟨_, _, _, _, .wakeC hc hq, same, none₀⟩
  | wakeB hc hq =>
    subst hX
    exact ⟨_, _, _, _, .wakeB hc hq, same, none₀⟩
  | @proc q es Y ys Bq hv hfr hbn =>
    obtain ⟨B₁, rfl, rfl⟩ := Proc.thread_eq_act hB hX
    have hret₁ : B₁.Returns := hret
    have hzQ : ∀ z, z ∈ ys ++ Bq.vars → z ∉ Q.vars := fun z hz hm =>
      hfr z hz (Proc.mem_vars_act_right (Proc.Returns.vars_thread hm B₁ hret₁))
    have hfr₁ : ∀ z, z ∈ ys ++ Bq.vars → z ∉ (Proc.act (.call q es) B₁).vars := by
      intro z hz hm
      have hm' : z ∈ Actual.varsL es ++ B₁.vars := hm
      apply hfr z hz
      show z ∈ Actual.varsL es ++ (B₁ ▹ Q).vars
      rcases List.mem_append.mp hm' with hm | hm
      · exact List.mem_append_left _ hm
      · exact List.mem_append_right _ (Proc.vars_sub_thread Q B₁ hm)
    have hbv₁ : ∀ y, y ∈ (Bq ▹ B₁).bv → y ∉ Q.vars := by
      intro y hy
      rcases Proc.mem_bv_thread B₁ y Bq hy with hy | hy
      · exact hzQ y (List.mem_append.mpr (Or.inr (Proc.mem_vars_of_mem_bv hy)))
      · exact hbv y (by simp [Proc.bv, hy])
    have e := expand_thread (es := es) hbv₁
      (fun x hx hy => hzQ x (List.mem_append.mpr (Or.inl hy)) hx) (fun y hy _ => hpv y hy)
    refine ⟨Subst.empty, _, _, _,
      .proc hv hfr₁ (fun c hc => ⟨(hbn c hc).1, fun hm => (hbn c hc).2 (Proc.bn_sub_thread Q c B₁ hm)⟩),
      ?_, hzQ⟩
    rw [Proc.subst_empty]
    exact e
  | query hq =>
    subst hX
    exact ⟨_, _, _, _, .query (QForm.unthread hB hq), same, none₀⟩
  | search hq hs =>
    subst hX
    exact ⟨_, _, _, _, .search (QForm.unthread hB hq) hs, same, none₀⟩
  | onceYes hθ =>
    obtain ⟨B₁, rfl, rfl⟩ := Proc.thread_eq_act hB hX
    exact ⟨_, _, _, _, .onceYes hθ,
      Proc.thread_subst_gen Q B₁ _ (fun y hy => hbv y (by simp [Proc.bv, hy])), none₀⟩
  | ifYes hθ =>
    obtain ⟨B₁, B₂, rfl, rfl, rfl⟩ := Proc.thread_eq_ite hB hX
    exact ⟨_, _, _, _, .ifYes hθ,
      Proc.thread_subst_gen Q B₁ _ (fun y hy => hbv y (List.mem_append.mpr (Or.inl hy))), none₀⟩
  | ifNo =>
    obtain ⟨B₁, B₂, rfl, rfl, rfl⟩ := Proc.thread_eq_ite hB hX
    exact ⟨_, _, _, _, .ifNo, thread_subst_empty B₂ Q, none₀⟩
  | allAns hη =>
    obtain ⟨B₁, rfl, rfl⟩ := Proc.thread_eq_act hB hX
    exact ⟨_, _, _, _, .allAns hη, (by rw [Proc.subst_empty]; rfl), none₀⟩
  | allDone hs hθ =>
    obtain ⟨B₁, rfl, rfl⟩ := Proc.thread_eq_act hB hX
    exact ⟨_, _, _, _, .allDone hs hθ,
      Proc.thread_subst_gen Q B₁ _ (fun y hy => hbv y (by simp [Proc.bv, hy])), none₀⟩
  | bulkAll hk hs hθ =>
    obtain ⟨B₁, rfl, rfl⟩ := Proc.thread_eq_act hB hX
    exact ⟨_, _, _, _, .bulkAll hk hs hθ,
      Proc.thread_subst_gen Q B₁ _ (fun y hy => hbv y (by simp [Proc.bv, hy])), none₀⟩

/-! ### Executions without the freshness convention -/

/-- **A step of task `i` without the freshness convention**: as `OwnStep13`, but the variables
the step introduces need only be fresh for the represented continuation `P[x̄ ↦ r̄]` (and for the
body, as every body step has them), as in an ordinary execution; they may occur in the tuple. -/
def UOwnStep13 (P : Program) (i : Ident) (xs : List Var) (Pc : Proc) (S : State13)
    (r : List Term) (B : Proc) (ℓ : Label13) (S' : State13) (r' : List Term) (B' : Proc) :
    Prop :=
  ∃ S'', OwnRule13 (FreshCont xs Pc) P i xs Pc S r B ℓ S'' r' B' ∧ S' = settle S''

/-- **An execution prefix of the kind of Corollary 1.1** in v0.13, without the freshness
convention: steps of other tasks, and steps of `i` that carry the call along. -/
inductive UExec13 (P : Program) (i : Ident) (xs : List Var) (Pc : Proc) :
    State13 → List Term → Proc → State13 → List Term → Proc → Prop where
  | refl {S : State13} {r : List Term} {B : Proc} : UExec13 P i xs Pc S r B S r B
  | other {S S₁ S₂ : State13} {ℓ : Label13} {j : Ident} {r r₂ : List Term} {B B₂ : Proc} :
      TStep13 P S ℓ j S₁ → j ≠ i → UExec13 P i xs Pc S₁ r B S₂ r₂ B₂ →
      UExec13 P i xs Pc S r B S₂ r₂ B₂
  | own {S S₁ S₂ : State13} {ℓ : Label13} {r r₁ r₂ : List Term} {B B₁ B₂ : Proc} :
      UOwnStep13 P i xs Pc S r B ℓ S₁ r₁ B₁ → UExec13 P i xs Pc S₁ r₁ B₁ S₂ r₂ B₂ →
      UExec13 P i xs Pc S r B S₂ r₂ B₂

/-- **A step of task `i` is a step of the call**: from a state where the process of `i` is
represented by `⟨r̄ ; B⟩`, with `B` not `0` and returning, every step of `i` is a step of the
call without the freshness convention, or it removes the task (R-ERROR, in a group or not, and
R-KILL). The hypotheses are the conditions of §1.7 that the sketch names, as in `tstep_own`. -/
theorem tstep13_own {P : Program} {i : Ident} {xs : List Var} {Pc : Proc} {S S' : State13}
    {ℓ : Label13} {r : List Term} {B : Proc} {s : Status} (h : TStep13 P S ℓ i S')
    (hi : S.T i = some ⟨rep xs Pc r B, s⟩) (hB : B ≠ .nil) (hret : B.Returns)
    (hbv : ∀ y, y ∈ B.bv → y ∉ (Pc.subst (Subst.zip xs r)).vars)
    (hpv : ∀ y, Cap.pvar y ∉ (Pc.subst (Subst.zip xs r)).fcaps)
    (hdom : ∀ x, x ∈ Pc.vars → x ∉ Pc.bv → x ∈ xs) (hlen : xs.length = r.length)
    (hθ : ∀ ℓ θ zs ns Φ' M' T', BStep13 P S (Others13 S i) ⟨B, s⟩ ℓ θ zs ns Φ' M' T' →
      ∀ y, y ∈ Pc.bv → θ y = none) :
    (∃ r' B', UOwnStep13 P i xs Pc S r B ℓ S' r' B') ∨ S'.T i = none := by
  obtain ⟨S'', h, rfl⟩ := h
  cases h with
  | «local» hi' hd hl =>
    rw [hi] at hi'
    cases hi'
    rename_i Φ' M' t'
    obtain ⟨R, s'⟩ := t'
    obtain ⟨θ, zs, ns, B', hb, hR, hz⟩ := lstep13_body hl hB hret hbv hpv
    have hfree : ∀ x, x ∈ Pc.vars → Subst.zip xs r x = none → θ x = none := by
      intro x hx hzx
      by_cases hb' : x ∈ Pc.bv
      · exact hθ _ _ _ _ _ _ _ hb x hb'
      · exact absurd hzx (Subst.zip_ne_none hlen (hdom x hx hb'))
    have e : R = rep xs Pc (Term.substL θ r) B' := by
      rw [hR, Proc.subst_zip_subst (fun y hy => hθ _ _ _ _ _ _ _ hb y hy) hfree]
    subst e
    exact Or.inl ⟨_, _, _, .local hi hd hb hl hz, rfl⟩
  | done hi' _ =>
    rw [hi] at hi'
    injection hi' with e
    injection e with e _
    exact absurd e (Proc.thread_ne_nil hB)
  | par hi' _ _ _ _ =>
    rw [hi] at hi'
    injection hi' with e
    injection e with e _
    exact absurd (Proc.thread_eq_par hB e) (fun e' => by rw [e'] at hret; exact hret)
  | spawn hi' hd hj =>
    have hi₀ := hi
    rw [hi] at hi'
    injection hi' with e
    injection e with e es'
    obtain ⟨B₁, rfl, rfl⟩ := Proc.thread_eq_act hB e
    subst es'
    exact Or.inl ⟨_, _, _, .spawn hi₀ hd hj, rfl⟩
  | group hi' hd hj hG =>
    have hi₀ := hi
    rw [hi] at hi'
    injection hi' with e
    injection e with e es'
    obtain ⟨B₁, rfl, rfl⟩ := Proc.thread_eq_act hB e
    subst es'
    exact Or.inl ⟨_, _, _, .group hi₀ hd hj hG, rfl⟩
  | error _ _ _ _ => exact Or.inr (setAt_same _ _ _)
  | caught _ _ _ _ => exact Or.inr (setAt_same _ _ _)
  | wakeDoomed hi' hs hd =>
    have hi₀ := hi
    rw [hi] at hi'
    injection hi' with e
    injection e with e es'
    subst e
    subst es'
    exact Or.inl ⟨_, _, _, .wakeDoomed hi₀ hs hd, rfl⟩
  | kill _ _ _ => exact Or.inr (setAt_same _ _ _)

/-- **A tracked execution prefix with re-representation**, v0.13: as `TExec13`, and the tuple
may be moved apart outside a set `K` that holds the variables of the body and of the
continuation, which leaves the represented task as it is. -/
inductive RExec13 (P : Program) (i : Ident) (xs : List Var) (Pc : Proc) :
    State13 → List Term → Proc → State13 → List Term → Proc → Prop where
  | refl {S : State13} {r : List Term} {B : Proc} : RExec13 P i xs Pc S r B S r B
  | other {S S₁ S₂ : State13} {ℓ : Label13} {j : Ident} {r r₂ : List Term} {B B₂ : Proc} :
      TStep13 P S ℓ j S₁ → j ≠ i → RExec13 P i xs Pc S₁ r B S₂ r₂ B₂ →
      RExec13 P i xs Pc S r B S₂ r₂ B₂
  | own {S S₁ S₂ : State13} {ℓ : Label13} {r r₁ r₂ : List Term} {B B₁ B₂ : Proc} :
      OwnStep13 P i xs Pc S r B ℓ S₁ r₁ B₁ → RExec13 P i xs Pc S₁ r₁ B₁ S₂ r₂ B₂ →
      RExec13 P i xs Pc S r B S₂ r₂ B₂
  | apart {S S₂ : State13} {r r₂ : List Term} {B B₂ : Proc} {K : List Var} {N : Nat} :
      (∀ v, v ∈ B.vars → v ∈ K) → (∀ v, v ∈ (Pc.subst (Subst.zip xs r)).vars → v ∈ K) →
      (∀ v, v ∈ K → v < N) →
      RExec13 P i xs Pc S (Term.substL (Subst.apart K N) r) B S₂ r₂ B₂ →
      RExec13 P i xs Pc S r B S₂ r₂ B₂

section Lift

variable {P : Program} {i : Ident} {xs : List Var} {Pc : Proc}

/-- Moving the tuple apart keeps the invariant: the represented task is the same. -/
theorem TGood13.reapart {τs : List Ty} {outs : List Term} (hbx : ∀ x, x ∈ xs → x ∉ Pc.bv)
    (hxs : ∀ x, x ∈ Term.varsL outs → x ∈ xs) (hlenτ : xs.length = τs.length) {Δ₀ : NCtx}
    {S : State13} {r : List Term} {B : Proc} (h : TGood13 P i xs τs outs Pc Δ₀ S r B)
    {K : List Var} {N : Nat} (hKB : ∀ v, v ∈ B.vars → v ∈ K)
    (hKc : ∀ v, v ∈ (Pc.subst (Subst.zip xs r)).vars → v ∈ K) (hN : ∀ v, v ∈ K → v < N) :
    TGood13 P i xs τs outs Pc Δ₀ S (Term.substL (Subst.apart K N) r) B := by
  obtain ⟨Δ, Pis, Pi, s, hle, hw, hi, hinv⟩ := h
  have hlen : xs.length = r.length := by
    obtain ⟨_, _, _, hr, _⟩ := hinv
    rw [hlenτ, hr.length]
  refine ⟨Δ, Pis, Pi, s, hle, hw, ?_, hinv.reapart hxs hlen hKB hN⟩
  rw [rep_congr (agree_apart hbx hKc) B]
  exact hi

/-- Along a tracked execution prefix with re-representation the invariant holds. -/
theorem RExec13.good {τs : List Ty} {outs : List Term} (hP : P.Ok) (hout : P.OutcomesTyped)
    (hbx : ∀ x, x ∈ xs → x ∉ Pc.bv) (hxs : ∀ x, x ∈ Term.varsL outs → x ∈ xs)
    (hlenτ : xs.length = τs.length) {S S' : State13} {r r' : List Term} {B B' : Proc}
    {Δ₀ : NCtx} (h : RExec13 P i xs Pc S r B S' r' B')
    (hg : TGood13 P i xs τs outs Pc Δ₀ S r B) : TGood13 P i xs τs outs Pc Δ₀ S' r' B' := by
  induction h with
  | refl => exact hg
  | other hs hj _ ih => exact ih (hg.other hP hout hs hj)
  | own ho _ ih => exact ih (hg.own hP hout hxs hlenτ ho)
  | apart hKB hKc hN _ ih => exact ih (hg.reapart hbx hxs hlenτ hKB hKc hN)

/-- (L1) for one step of the task: with the tuple moved apart outside the body and the
continuation, a step without the freshness convention is a tracked one, to the same state. The
rules that substitute nothing need no move. -/
theorem UOwnStep13.lift (hbx : ∀ x, x ∈ xs → x ∉ Pc.bv) {S S₁ : State13} {r r₁ : List Term}
    {B B₁ : Proc} {ℓ : Label13} (ho : UOwnStep13 P i xs Pc S r B ℓ S₁ r₁ B₁) (t : List Term)
    (ht : ∀ x, x ∈ Pc.vars → Subst.zip xs t x = Subst.zip xs r x) :
    ∃ t₁, (∀ {S₂ : State13} {t₂ : List Term} {B₂ : Proc},
        RExec13 P i xs Pc S₁ t₁ B₁ S₂ t₂ B₂ → RExec13 P i xs Pc S t B S₂ t₂ B₂) ∧
      ∀ x, x ∈ Pc.vars → Subst.zip xs t₁ x = Subst.zip xs r₁ x := by
  obtain ⟨S'', ho, rfl⟩ := ho
  cases ho with
  | @«local» _ s _ θ zs ns Φ' M' _ s' hi hd hb hl hz =>
    -- the continuation, the same for `t̄` and `r̄`
    have hK : Pc.subst (Subst.zip xs t) = Pc.subst (Subst.zip xs r) :=
      Proc.subst_congr Pc _ _ ht
    -- what is kept: the body and the continuation; the rest moves above `N`
    let K : List Var := B.vars ++ (Pc.subst (Subst.zip xs t)).vars
    let N : Nat := (zs ++ K).sum + 1
    have hKB : ∀ v, v ∈ B.vars → v ∈ K := fun v hv => List.mem_append_left _ hv
    have hKc : ∀ v, v ∈ (Pc.subst (Subst.zip xs t)).vars → v ∈ K :=
      fun v hv => List.mem_append_right _ hv
    have hN : ∀ v, v ∈ K → v < N := fun v hv => List.lt_sum_succ _ (List.mem_append_right _ hv)
    have ht₁ := fun x hx => (agree_apart (N := N) hbx hKc x hx).trans (ht x hx)
    have hfresh : FreshTuple (Term.substL (Subst.apart K N) t) zs := by
      intro z hz' hm
      rcases Subst.apart_vars hm with hk | hn
      · rcases List.mem_append.mp hk with hk | hk
        · exact hb.zs_fresh z hz' hk
        · rw [hK] at hk
          exact hz z hz' hk
      · exact absurd hn (Nat.not_le.mpr (List.lt_sum_succ _ (List.mem_append_left _ hz')))
    have e₀ := rep_congr ht₁ B
    have e₁ := rep_congr (agree_substL ht₁ θ) B₁
    have ho : OwnRule13 FreshTuple P i xs Pc S _ B ℓ _ _ B₁ :=
      .local (by rw [e₀]; exact hi) hd hb (by rw [e₀, e₁]; exact hl) hfresh
    rw [e₁] at ho
    exact ⟨_, fun hT => .apart hKB hKc hN (.own ⟨_, ho, rfl⟩ hT), agree_substL ht₁ θ⟩
  | @spawn q es _ j hi hd hj =>
    have e₀ := rep_congr ht (.act (.spawn q es) B₁)
    have e₁ := rep_congr ht B₁
    have ho : OwnRule13 FreshTuple P i xs Pc S t (.act (.spawn q es) B₁) .tau _ t B₁ :=
      .spawn (by rw [e₀]; exact hi) hd hj
    rw [e₁] at ho
    exact ⟨t, fun hT => .own ⟨_, ho, rfl⟩ hT, ht⟩
  | @group φ q es _ j g hi hd hj hG =>
    have e₀ := rep_congr ht (.act (.group (.fut φ) q es) B₁)
    have e₁ := rep_congr ht B₁
    have ho : OwnRule13 FreshTuple P i xs Pc S t (.act (.group (.fut φ) q es) B₁) .tau _ t B₁ :=
      .group (by rw [e₀]; exact hi) hd hj hG
    rw [e₁] at ho
    exact ⟨t, fun hT => .own ⟨_, ho, rfl⟩ hT, ht⟩
  | wakeDoomed hi hs hd =>
    have e₀ := rep_congr ht B
    have ho : OwnRule13 FreshTuple P i xs Pc S t B .tau _ t B :=
      .wakeDoomed (by rw [e₀]; exact hi) hs hd
    rw [e₀] at ho
    exact ⟨t, fun hT => .own ⟨_, ho, rfl⟩ hT, ht⟩

/-- **Lifting (L1)–(L3), v0.13.** An execution prefix without the freshness convention, from
the call `⟨ū ; B⟩`, has a tracked one with re-representation from any tuple `t̄` that agrees with
`ū` on the variables of `P`, through the same states; the tuples keep agreeing, so both
represent the same task at every point. -/
theorem UExec13.lift (hbx : ∀ x, x ∈ xs → x ∉ Pc.bv) {S S' : State13} {u u' : List Term}
    {B B' : Proc} (h : UExec13 P i xs Pc S u B S' u' B') :
    ∀ t : List Term, (∀ x, x ∈ Pc.vars → Subst.zip xs t x = Subst.zip xs u x) →
      ∃ t', RExec13 P i xs Pc S t B S' t' B' ∧
        ∀ x, x ∈ Pc.vars → Subst.zip xs t' x = Subst.zip xs u' x := by
  induction h with
  | refl => exact fun t ht => ⟨t, .refl, ht⟩
  | other hs hj _ ih =>
    intro t ht
    obtain ⟨t', hT, h'⟩ := ih t ht
    exact ⟨t', .other hs hj hT, h'⟩
  | own ho _ ih =>
    intro t ht
    obtain ⟨t₁, hstep, h₁⟩ := ho.lift hbx t ht
    obtain ⟨t', hT, h'⟩ := ih t₁ h₁
    exact ⟨t', hstep hT, h'⟩

/-- A tracked execution prefix is one with re-representation. -/
theorem TExec13.rexec {S S' : State13} {r r' : List Term} {B B' : Proc}
    (h : TExec13 P i xs Pc S r B S' r' B') : RExec13 P i xs Pc S r B S' r' B' := by
  induction h with
  | refl => exact .refl
  | other hs hj _ ih => exact .other hs hj ih
  | own ho _ ih => exact .own ho ih

end Lift

/-- **Corollary 1.1 of v0.13 for every execution**: as `corollary1_1_13`, for an execution
prefix without the freshness convention. It has a tracked one with re-representation through
the same states, whose final tuple `r̄ₙ` represents the same final task, and the conclusions
hold for the return map `[x̄ ↦ r̄ₙ]`. (The untracked tuple `ūₙ` can be wrong in a component whose
entry variable `P` does not use, §4.5, R2; the tracked one is the return map.) -/
theorem corollary1_1_13_every {P : Program} (hP : P.Ok) (hout : P.OutcomesTyped) {Δ : NCtx}
    {S : State13} {Pis : Ident → PCtx} (hw : WTW13 P Δ S Pis) {i : Ident} {q : Ref}
    {es : List Actual} {Pc : Proc} {xs : List Var} {τs : List Ty} {Γ : Ctx} (hU : Γ.AllU)
    (hi : S.T i = some ⟨.act (.call q es) Pc, .run⟩)
    (hty : Typed P.D VSet.empty Γ Δ (Pis i) (.act (.call q es) Pc))
    (hdom : ∀ x, Γ x ≠ none ↔ x ∈ xs) (hxτ : TyL P.D Δ Γ (xs.map Term.var) τs)
    {sig : List ParamTy} (hsig : P.D.HasProcSig q sig)
    {Sₙ : State13} {uₙ : List Term}
    (hexec : UExec13 P i xs Pc S (xs.map Term.var) (.act (.call q es) .nil) Sₙ uₙ .nil) :
    ∃ rₙ : List Term,
      RExec13 P i xs Pc S (xs.map Term.var) (.act (.call q es) .nil) Sₙ rₙ .nil ∧
      Pc.subst (Subst.zip xs rₙ) = Pc.subst (Subst.zip xs uₙ) ∧
      Returned13 P Δ Γ i xs Pc (pOuts sig es) Sₙ rₙ := by
  have hbx : ∀ x, x ∈ xs → x ∉ Pc.bv := fun x hx hb =>
    (hdom x).mpr hx (hty.bv_fresh x (Proc.mem_bv_act_iff.mpr (Or.inr hb)))
  have hlenτ : xs.length = τs.length := by simpa using hxτ.length
  obtain ⟨rₙ, hT, hag⟩ := hexec.lift hbx (xs.map Term.var) (fun _ _ => rfl)
  exact ⟨rₙ, hT, Proc.subst_congr Pc _ _ hag,
    corollary1_1_13_of hw hU hi hty hdom hxτ hsig
      (fun hxs hg => hT.good hP hout hbx hxs hlenτ hg)⟩

end StreamLog
