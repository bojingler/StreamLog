/-
StreamLog v0.13, §4.3, Corollary 1.1 for v0.13: tracked calls.

The definitions of `Corollary11` for the rules of v0.13: the steps of a body with the
substitution they apply (`BStep13`), their soundness (`bstep13_sound`), the steps of the
calling task that carry the tracked call `⟨r̄ ; B⟩` (`OwnStep13`) and tracked execution
prefixes (`TExec13`). `CInv`, the invariant of the sketch, `rep` and the lemmas about `▹` are
those of `Corollary11`.

What is new:

* *A receive of a message with capabilities.* The step applies `[x ↦ v, ȳ ↦ φ̄!]`. The value
  part reaches the whole process and so the tuple; the capability part reaches the body only,
  because the continuation `P[x̄ ↦ r̄]` has no free promise variable (it is part of a task,
  §3.1): `recvCont_thread`. The tuple holds terms, which contain no promise.
* *The end of a stream.* R-ON-END is a step of the body to its second branch. A receive or a
  send that fails (R-RECV-END, R-SEND-GONE) is R-ERROR: the task is gone and does not return.
* *Groups.* R-GROUP is a step of the body as R-SPAWN is: the head goes, nothing is substituted.
  A doomed task takes R-WAKE, which leaves the tracked call as it is, or R-KILL, after which it
  is gone; so it does not return (`OwnStep13.doomed`).
* *Settling* after each step does not change the tasks.
-/
import StreamLog.Twin13
import StreamLog.Corollary11

namespace StreamLog

/-! ### `▹` and the forms of v0.13 -/

theorem Actual.caps_subst (θ : Subst) : ∀ es : List Actual,
    Actual.caps (es.map (Actual.subst θ)) = Actual.caps es
  | [] => rfl
  | .tm _ :: es => Actual.caps_subst θ es
  | .cap w :: es => by
    show w :: Actual.caps (es.map (Actual.subst θ)) = w :: Actual.caps es
    rw [Actual.caps_subst θ es]

theorem Action.caps_subst (θ : Subst) (a : Action) : (a.subst θ).caps = a.caps := by
  cases a with
  | call q es => exact Actual.caps_subst θ es
  | spawn q es => exact Actual.caps_subst θ es
  | group w q es =>
    show w :: Actual.caps (es.map (Actual.subst θ)) = w :: Actual.caps es
    rw [Actual.caps_subst θ es]
  | _ => rfl

/-- A value substitution does not touch the capabilities of a process. -/
theorem Proc.fcaps_subst : ∀ (P : Proc) (θ : Subst), (P.subst θ).fcaps = P.fcaps
  | .nil, _ => rfl
  | .act a P, θ => by
    show (a.subst θ).caps ++ (P.subst (θ.under a)).fcaps = a.caps ++ P.fcaps
    rw [Action.caps_subst, Proc.fcaps_subst P]
  | .ite _ _ P Q, θ => by
    show (P.subst θ).fcaps ++ (Q.subst θ).fcaps = P.fcaps ++ Q.fcaps
    rw [Proc.fcaps_subst P, Proc.fcaps_subst Q]
  | .par P Q, θ => by
    show (P.subst θ).fcaps ++ (Q.subst θ).fcaps = P.fcaps ++ Q.fcaps
    rw [Proc.fcaps_subst P, Proc.fcaps_subst Q]
  | .newc _ _ _ P, θ => Proc.fcaps_subst P θ
  | .newf φ _ P, θ => by
    show ((P.subst θ).fcaps).filter _ = P.fcaps.filter _
    rw [Proc.fcaps_subst P]
  | .ex x _ P, θ => Proc.fcaps_subst P (θ.erase x)
  | .recvc _ x ys P, θ => by
    show ((P.subst (θ.erase x)).fcaps).filter _ = P.fcaps.filter _
    rw [Proc.fcaps_subst P]
  | .on _ x ys P Q, θ => by
    show ((P.subst (θ.erase x)).fcaps).filter _ ++ (Q.subst θ).fcaps = P.fcaps.filter _ ++ Q.fcaps
    rw [Proc.fcaps_subst P, Proc.fcaps_subst Q]
  | .newce _ _ _ _ _ P, θ => Proc.fcaps_subst P θ

theorem Proc.sendView_thread {B Q B₁ : Proc} {k t : Term} {ws : List Cap}
    (h : B.sendView = some (k, t, ws, B₁)) : (B ▹ Q).sendView = some (k, t, ws, B₁ ▹ Q) := by
  cases B with
  | act a B' =>
    cases a with
    | send k' t' =>
      simp only [Proc.sendView, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      rfl
    | sendc k' t' ws' =>
      simp only [Proc.sendView, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      rfl
    | _ => simp [Proc.sendView] at h
  | _ => simp [Proc.sendView] at h

theorem Proc.recvView_thread {B Q B₁ : Proc} {k : Term} {x : Var} {ys : List Var}
    (h : B.recvView = some (k, x, ys, B₁)) : (B ▹ Q).recvView = some (k, x, ys, B₁ ▹ Q) := by
  cases B with
  | act a B' =>
    cases a with
    | recv k' x' =>
      simp only [Proc.recvView, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      rfl
    | _ => simp [Proc.recvView] at h
  | recvc k' x' ys' B' =>
    simp only [Proc.recvView, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rfl
  | _ => simp [Proc.recvView] at h

/-- The binders of what follows a receive are binders of the receive. -/
theorem Proc.recvView_bv {B B₁ : Proc} {k : Term} {x : Var} {ys : List Var}
    (h : B.recvView = some (k, x, ys, B₁)) {y : Var} (hy : y ∈ B₁.bv) : y ∈ B.bv := by
  cases B with
  | act a B' =>
    cases a with
    | recv k' x' =>
      simp only [Proc.recvView, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      simp [Proc.bv, hy]
    | _ => simp [Proc.recvView] at h
  | recvc k' x' ys' B' =>
    simp only [Proc.recvView, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    simp [Proc.bv, hy]
  | _ => simp [Proc.recvView] at h

/-- **A receive with capabilities under `▹`.** `[x ↦ v, ȳ ↦ φ̄!]` on `B ▹ Q` is the whole of it
on `B` and the value part on `Q`, when no binder of `B` occurs in `Q` and `Q` has no free
promise variable. -/
theorem recvCont_thread {x : Var} {ys : List Var} {m : Msg} {B Q : Proc}
    (hbv : ∀ y, y ∈ B.bv → y ∉ Q.vars) (hpv : ∀ y, Cap.pvar y ∉ Q.fcaps) :
    recvCont x ys m (B ▹ Q) = recvCont x ys m B ▹ Q.subst (Subst.single x m.v) := by
  unfold recvCont
  rw [Proc.thread_subst_gen Q B _ hbv, Proc.thread_csubst]
  intro ρ' _
  refine Proc.csubst_id _ (fun y hy => ?_)
  rw [Proc.fcaps_subst] at hy
  exact absurd hy (hpv y)

/-! ### The steps of a body -/

/-- The rules of `LStep13` read on the head of a body `B`, with the substitution `θ` they apply
to the whole process (empty for a rule that applies none) and the variables `zs` and names `ns`
they introduce. For a receive with capabilities `θ` is the value part. By `bstep13_sound` a
step of `B` is a step of `B ▹ Q` that applies `θ` to `Q`. -/
inductive BStep13 (P : Program) (S : State13) (others : Name → Prop) :
    Task → Label13 → Subst → List Var → List Name →
      FStore → (Name → Option MBox) → Task → Prop where
  | newc {c : Name} {τ : Ty} {κ : Nat} {B : Proc} :
      Unalloc13 P S c → ¬ others c →
      BStep13 P S others ⟨.newc c τ κ B, .run⟩ .tau Subst.empty [] [] S.Φ
        (setAt S.M c (some ⟨[], κ, none, none⟩)) ⟨B, .run⟩
  | newce {c cp cm : Name} {τ : Ty} {κ : Nat} {B : Proc} :
      Unalloc13 P S c → Unalloc13 P S cp → Unalloc13 P S cm → c ≠ cp → c ≠ cm → cp ≠ cm →
      ¬ others c → ¬ others cp → ¬ others cm →
      BStep13 P S others ⟨.newce c cp cm τ κ B, .run⟩ .tau Subst.empty [] [] S.Φ
        (setAt S.M c (some ⟨[], κ, none, some (cp, cm)⟩)) ⟨B, .run⟩
  | newf {φ : Name} {τ : Ty} {B : Proc} :
      Unalloc13 P S φ → ¬ others φ →
      BStep13 P S others ⟨.newf φ τ B, .run⟩ .tau Subst.empty [] []
        (setAt S.Φ φ (some .unbound)) S.M ⟨B, .run⟩
  | ex {x : Var} {τ : Ty} {B : Proc} {x' : Var} :
      x' ≠ x → x' ∉ B.vars →
      BStep13 P S others ⟨.ex x τ B, .run⟩ .tau (Subst.single x (.var x')) [x'] [] S.Φ S.M
        ⟨B.subst (Subst.single x (.var x')), .run⟩
  | unify {t₁ t₂ : Term} {B : Proc} {θ : Subst} :
      IsMgu θ [t₁] [t₂] →
      BStep13 P S others ⟨.act (.unify t₁ t₂) B, .run⟩ .tau θ [] [] S.Φ S.M ⟨B.subst θ, .run⟩
  | send {B₀ B : Proc} {k c : Name} {t : Term} {ws : List Cap} {φs : List Name} {mb : MBox} :
      B₀.sendView = some (.name k, t, ws, B) → S.M c = some mb → mb.SendPos c k →
      mb.q.length < mb.κ → ¬ PlainlyAbandoned S c → t.vars = [] → ws = φs.map Cap.fut →
      BStep13 P S others ⟨B₀, .run⟩ .tau Subst.empty [] [] S.Φ
        (setAt S.M c (some { mb with q := mb.q ++ [⟨t, φs⟩] })) ⟨B, .run⟩
  | sendBlk {B₀ B : Proc} {k c : Name} {t : Term} {ws : List Cap} {mb : MBox} :
      B₀.sendView = some (.name k, t, ws, B) → S.M c = some mb → mb.Base c k →
      mb.q.length = mb.κ → ¬ Abandoned S c →
      BStep13 P S others ⟨B₀, .run⟩ .tau Subst.empty [] [] S.Φ S.M ⟨B₀, .blk c⟩
  | out {B₀ B : Proc} {c : Name} {t : Term} :
      B₀.sendView = some (.name c, t, [], B) → P.D.ext c ≠ none → t.vars = [] →
      BStep13 P S others ⟨B₀, .run⟩ (.out c t) Subst.empty [] [] S.Φ S.M ⟨B, .run⟩
  | recv {B₀ B : Proc} {k c : Name} {x : Var} {ys : List Var} {mb : MBox} {m : Msg}
      {q : List Msg} :
      B₀.recvView = some (.name k, x, ys, B) → S.M c = some mb → mb.RecvPos c k →
      mb.q = m :: q →
      BStep13 P S others ⟨B₀, .run⟩ .tau (Subst.single x m.v) [] [] S.Φ
        (setAt S.M c (some { mb with q := q })) ⟨recvCont x ys m B, .run⟩
  | recvEmpty {B₀ B : Proc} {k c : Name} {x : Var} {ys : List Var} {mb : MBox} :
      B₀.recvView = some (.name k, x, ys, B) → S.M c = some mb → mb.Base c k →
      mb.q = [] → ¬ Closed S c →
      BStep13 P S others ⟨B₀, .run⟩ .tau Subst.empty [] [] S.Φ S.M ⟨B₀, .waitc c⟩
  | inp {B₀ B : Proc} {c : Name} {x : Var} {v : Term} {τ : Ty} :
      B₀.recvView = some (.name c, x, [], B) → P.D.ext c = some (.ch τ) →
      HasTy P.D NCtx.empty Ctx.empty v τ →
      BStep13 P S others ⟨B₀, .run⟩ (.inp c v) (Subst.single x v) [] [] S.Φ S.M
        ⟨B.subst (Subst.single x v), .run⟩
  | onRecv {k c : Name} {x : Var} {ys : List Var} {B₁ B₂ : Proc} {mb : MBox} {m : Msg}
      {q : List Msg} :
      S.M c = some mb → mb.RecvPos c k → mb.q = m :: q →
      BStep13 P S others ⟨.on (.name k) x ys B₁ B₂, .run⟩ .tau (Subst.single x m.v) [] [] S.Φ
        (setAt S.M c (some { mb with q := q })) ⟨recvCont x ys m B₁, .run⟩
  | onEmpty {k c : Name} {x : Var} {ys : List Var} {B₁ B₂ : Proc} {mb : MBox} :
      S.M c = some mb → mb.Base c k → mb.q = [] → ¬ Closed S c →
      BStep13 P S others ⟨.on (.name k) x ys B₁ B₂, .run⟩ .tau Subst.empty [] [] S.Φ S.M
        ⟨.on (.name k) x ys B₁ B₂, .waitc c⟩
  | onEnd {k c : Name} {x : Var} {ys : List Var} {B₁ B₂ : Proc} {mb : MBox} :
      S.M c = some mb → mb.Base c k → mb.q = [] → Closed S c → mb.mark = none →
      BStep13 P S others ⟨.on (.name k) x ys B₁ B₂, .run⟩ .tau Subst.empty [] [] S.Φ S.M
        ⟨B₂, .run⟩
  | onIn {c : Name} {x : Var} {B₁ B₂ : Proc} {v : Term} {τ : Ty} :
      P.D.ext c = some (.ch τ) → HasTy P.D NCtx.empty Ctx.empty v τ →
      BStep13 P S others ⟨.on (.name c) x [] B₁ B₂, .run⟩ (.inp c v) (Subst.single x v) [] []
        S.Φ S.M ⟨B₁.subst (Subst.single x v), .run⟩
  | bind {φ : Name} {t : Term} {B : Proc} :
      S.Φ φ = some .unbound → t.vars = [] →
      BStep13 P S others ⟨.act (.bind (.fut φ) t) B, .run⟩ .tau Subst.empty [] []
        (setAt S.Φ φ (some (.val t))) S.M ⟨B, .run⟩
  | waitReady {φ : Name} {x : Var} {B : Proc} {v : Term} :
      S.Φ φ = some (.val v) →
      BStep13 P S others ⟨.act (.wait (.name φ) x) B, .run⟩ .tau (Subst.single x v) [] [] S.Φ S.M
        ⟨B.subst (Subst.single x v), .run⟩
  | waitSusp {φ : Name} {x : Var} {B : Proc} :
      S.Φ φ = some .unbound →
      BStep13 P S others ⟨.act (.wait (.name φ) x) B, .run⟩ .tau Subst.empty [] [] S.Φ S.M
        ⟨.act (.wait (.name φ) x) B, .waitf φ⟩
  | wakeF {B : Proc} {φ : Name} {f : FutVal} :
      S.Φ φ = some f → f ≠ .unbound →
      BStep13 P S others ⟨B, .waitf φ⟩ .tau Subst.empty [] [] S.Φ S.M ⟨B, .run⟩
  | wakeC {B : Proc} {c : Name} {mb : MBox} :
      S.M c = some mb → (mb.q ≠ [] ∨ Closed S c) →
      BStep13 P S others ⟨B, .waitc c⟩ .tau Subst.empty [] [] S.Φ S.M ⟨B, .run⟩
  | wakeB {B : Proc} {c : Name} {mb : MBox} :
      S.M c = some mb → (mb.q.length < mb.κ ∨ Abandoned S c) →
      BStep13 P S others ⟨B, .blk c⟩ .tau Subst.empty [] [] S.Φ S.M ⟨B, .run⟩
  | proc {q : Ref} {es : List Actual} {B : Proc} {ys : List Var} {Bq : Proc} :
      P.procVariant q ys Bq →
      (∀ z, z ∈ ys ++ Bq.vars → z ∉ (Proc.act (.call q es) B).vars) →
      (∀ c, c ∈ Bq.bn → Unalloc13 P S c ∧ c ∉ B.bn) →
      BStep13 P S others ⟨.act (.call q es) B, .run⟩ .tau Subst.empty (ys ++ Bq.vars) Bq.bn
        S.Φ S.M ⟨expand ys Bq es B, .run⟩
  | query {H : Proc} {p : PredSym} {ū : List Term} {ot : Option Term} :
      QForm H p ū ot →
      BStep13 P S others ⟨H, .run⟩ .tau Subst.empty [] [] S.Φ S.M
        ⟨H, .srch [rootBranch p ū] []⟩
  | search {H : Proc} {p : PredSym} {ū : List Term} {ot : Option Term} {Ξ Ξ' : Stack}
      {A : List Term} :
      QForm H p ū ot → SStep P Ξ Ξ' →
      BStep13 P S others ⟨H, .srch Ξ A⟩ .tau Subst.empty [] [] S.Φ S.M ⟨H, .srch Ξ' A⟩
  | onceYes {p : PredSym} {ū : List Term} {B : Proc} {r : List Term} {Ξ : Stack}
      {A : List Term} {θ : Subst} :
      IsMgu θ ū r →
      BStep13 P S others ⟨.act (.once p ū) B, .srch ((r, .nil) :: Ξ) A⟩ .tau θ [] [] S.Φ S.M
        ⟨B.subst θ, .run⟩
  | ifYes {p : PredSym} {ū : List Term} {B₁ B₂ : Proc} {r : List Term} {Ξ : Stack}
      {A : List Term} {θ : Subst} :
      IsMgu θ ū r →
      BStep13 P S others ⟨.ite p ū B₁ B₂, .srch ((r, .nil) :: Ξ) A⟩ .tau θ [] [] S.Φ S.M
        ⟨B₁.subst θ, .run⟩
  | ifNo {p : PredSym} {ū : List Term} {B₁ B₂ : Proc} {A : List Term} :
      BStep13 P S others ⟨.ite p ū B₁ B₂, .srch [] A⟩ .tau Subst.empty [] [] S.Φ S.M ⟨B₂, .run⟩
  | allAns {d t : Term} {p : PredSym} {ū : List Term} {B : Proc} {r : List Term} {Ξ : Stack}
      {A : List Term} {η : Subst} :
      IsMgu η ū r →
      BStep13 P S others ⟨.act (.all .dfs d t p ū) B, .srch ((r, .nil) :: Ξ) A⟩ .tau
        Subst.empty [] [] S.Φ S.M ⟨.act (.all .dfs d t p ū) B, .srch Ξ (A ++ [t.subst η])⟩
  | allDone {d t : Term} {p : PredSym} {ū : List Term} {B : Proc} {A : List Term} {s : Term}
      {θ : Subst} :
      SetOf P (fun v => v ∈ A) s → IsMgu θ [d] [s] →
      BStep13 P S others ⟨.act (.all .dfs d t p ū) B, .srch [] A⟩ .tau θ [] [] S.Φ S.M
        ⟨B.subst θ, .run⟩
  | bulkAll {kd : AllKind} {d t : Term} {p : Ref} {ū : List Term} {B : Proc} {s : Term}
      {θ : Subst} :
      kd ≠ .dfs → SetOf P (BulkAns P t p.sym ū) s → IsMgu θ [d] [s] →
      BStep13 P S others ⟨.act (.all kd d t (.user p) ū) B, .run⟩ .tau θ [] [] S.Φ S.M
        ⟨B.subst θ, .run⟩

/-- **Soundness of the body steps of v0.13.** A step of `B` is a step of `B ▹ Q` that applies
its substitution to `Q`, when the binders of `B` and what the step introduces are apart from
`Q`, and `Q` has no promise variable. -/
theorem bstep13_sound {P : Program} {S : State13} {others : Name → Prop}
    {B : Proc} {s : Status} {ℓ : Label13} {θ : Subst} {zs : List Var} {ns : List Name}
    {Φ' : FStore} {M' : Name → Option MBox} {B' : Proc} {s' : Status} {Q : Proc}
    (h : BStep13 P S others ⟨B, s⟩ ℓ θ zs ns Φ' M' ⟨B', s'⟩)
    (hbv : ∀ y, y ∈ B.bv → y ∉ Q.vars) (hzs : ∀ z, z ∈ zs → z ∉ Q.vars)
    (hns : ∀ c, c ∈ ns → c ∉ Q.bn) (hpv : ∀ y, Cap.pvar y ∉ Q.fcaps) :
    LStep13 P S others ⟨B ▹ Q, s⟩ ℓ Φ' M' ⟨B' ▹ Q.subst θ, s'⟩ := by
  cases h with
  | newc hu ho => rw [Proc.subst_empty]; exact .newc hu ho
  | newce h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ =>
    rw [Proc.subst_empty]; exact .newce h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  | newf hu ho => rw [Proc.subst_empty]; exact .newf hu ho
  | @ex x τ B₁ x' h₁ h₂ =>
    rw [← Proc.thread_subst_gen Q B₁ _ (fun y hy => hbv y (List.mem_cons_of_mem x hy))]
    refine .ex h₁ (fun hm => ?_)
    rcases Proc.mem_vars_thread Q x' B₁ hm with hm | hm
    · exact h₂ hm
    · exact hzs x' (List.mem_singleton.mpr rfl) hm
  | @unify t₁ t₂ B₁ θ hθ =>
    rw [← Proc.thread_subst_gen Q B₁ θ (fun y hy => hbv y (by simp [Proc.bv, hy]))]
    exact .unify hθ
  | send hv hc hp hl ha ht hw =>
    rw [Proc.subst_empty]; exact .send (Proc.sendView_thread hv) hc hp hl ha ht hw
  | sendBlk hv hc hp hl ha =>
    rw [Proc.subst_empty]; exact .sendBlk (Proc.sendView_thread hv) hc hp hl ha
  | out hv he ht => rw [Proc.subst_empty]; exact .out (Proc.sendView_thread hv) he ht
  | recv hv hc hp hq =>
    rw [← recvCont_thread (fun y hy => hbv y (Proc.recvView_bv hv hy)) hpv]
    exact .recv (Proc.recvView_thread hv) hc hp hq
  | recvEmpty hv hc hp hq hcl =>
    rw [Proc.subst_empty]; exact .recvEmpty (Proc.recvView_thread hv) hc hp hq hcl
  | inp hv he ht =>
    rw [← Proc.thread_subst_gen Q _ _ (fun y hy => hbv y (Proc.recvView_bv hv hy))]
    exact .inp (Proc.recvView_thread hv) he ht
  | onRecv hc hp hq =>
    rw [← recvCont_thread (fun y hy => hbv y (by simp [Proc.bv, hy])) hpv]
    exact .onRecv hc hp hq
  | onEmpty hc hp hq hcl => rw [Proc.subst_empty]; exact .onEmpty hc hp hq hcl
  | onEnd hc hp hq hcl hm => rw [Proc.subst_empty]; exact .onEnd hc hp hq hcl hm
  | onIn he ht =>
    rw [← Proc.thread_subst_gen Q _ _ (fun y hy => hbv y (by simp [Proc.bv, hy]))]
    exact .onIn he ht
  | bind hφ hv => rw [Proc.subst_empty]; exact .bind hφ hv
  | @waitReady φ x B₁ v hφ =>
    rw [← Proc.thread_subst_gen Q B₁ _ (fun y hy => hbv y (by simp [Proc.bv, hy]))]
    exact .waitReady hφ
  | waitSusp hφ => rw [Proc.subst_empty]; exact .waitSusp hφ
  | wakeF hφ hf => rw [Proc.subst_empty]; exact .wakeF hφ hf
  | wakeC hc hq => rw [Proc.subst_empty]; exact .wakeC hc hq
  | wakeB hc hq => rw [Proc.subst_empty]; exact .wakeB hc hq
  | @proc q es B₁ ys Bq hv hfr hbn =>
    rw [Proc.subst_empty]
    have hzQ : ∀ z, z ∈ ys ++ Bq.vars → z ∉ Q.vars := hzs
    rw [← expand_thread (fun y hy => ?_) (fun x hx hy => hzQ x (List.mem_append.mpr (Or.inl hy)) hx)
      (fun y hy _ => hpv y hy)]
    · refine .proc hv (fun z hz hm => ?_) (fun c hc => ⟨(hbn c hc).1, fun hm => ?_⟩)
      · have hm' : z ∈ Actual.varsL es ++ (B₁ ▹ Q).vars := hm
        rcases List.mem_append.mp hm' with hm | hm
        · exact hfr z hz (List.mem_append.mpr (Or.inl hm))
        · rcases Proc.mem_vars_thread Q z B₁ hm with hm | hm
          · exact hfr z hz (List.mem_append.mpr (Or.inr hm))
          · exact hzQ z hz hm
      · rcases Proc.mem_bn_thread Q c B₁ hm with hm | hm
        · exact (hbn c hc).2 hm
        · exact hns c hc hm
    · rcases Proc.mem_bv_thread B₁ y Bq hy with hy | hy
      · exact hzQ y (List.mem_append.mpr (Or.inr (Proc.mem_vars_of_mem_bv hy)))
      · exact hbv y (by simp [Proc.bv, hy])
  | query hq => rw [Proc.subst_empty]; exact .query hq.thread
  | search hq hs => rw [Proc.subst_empty]; exact .search hq.thread hs
  | @onceYes p ū B₁ r Ξ A θ hθ =>
    rw [← Proc.thread_subst_gen Q B₁ θ (fun y hy => hbv y (by simp [Proc.bv, hy]))]
    exact .onceYes hθ
  | @ifYes p ū B₁ B₂ r Ξ A θ hθ =>
    rw [← Proc.thread_subst_gen Q B₁ θ (fun y hy => hbv y (List.mem_append.mpr (Or.inl hy)))]
    exact .ifYes hθ
  | ifNo => rw [Proc.subst_empty]; exact .ifNo
  | allAns hη => rw [Proc.subst_empty]; exact .allAns hη
  | @allDone d t p ū B₁ A s θ hs hθ =>
    rw [← Proc.thread_subst_gen Q B₁ θ (fun y hy => hbv y (by simp [Proc.bv, hy]))]
    exact .allDone hs hθ
  | @bulkAll kd d t p ū B₁ s θ hk hs hθ =>
    rw [← Proc.thread_subst_gen Q B₁ θ (fun y hy => hbv y (by simp [Proc.bv, hy]))]
    exact .bulkAll hk hs hθ

/-! ### Tracked executions -/

/-- A step of the tracked task `i`, before settling: an actual rule of the task whose process
is represented by `⟨r̄ ; B⟩` before and by the new tracked call after. `fresh r̄ zs` is the
condition on the variables the step introduces: for tracked executions the freshness convention
(`FreshTuple`), for arbitrary ones freshness for the continuation (`FreshCont`). R-SPAWN,
R-GROUP and the wake of a doomed task keep the tuple. -/
inductive OwnRule13 (fresh : List Term → List Var → Prop) (P : Program) (i : Ident)
    (xs : List Var) (Pc : Proc) :
    State13 → List Term → Proc → Label13 → State13 → List Term → Proc → Prop where
  | «local» {S : State13} {r : List Term} {B : Proc} {s : Status} {ℓ : Label13} {θ : Subst}
      {zs : List Var} {ns : List Name} {Φ' : FStore} {M' : Name → Option MBox} {B' : Proc}
      {s' : Status} :
      S.T i = some ⟨rep xs Pc r B, s⟩ → ¬ Doomed S i →
      BStep13 P S (Others13 S i) ⟨B, s⟩ ℓ θ zs ns Φ' M' ⟨B', s'⟩ →
      LStep13 P S (Others13 S i) ⟨rep xs Pc r B, s⟩ ℓ Φ' M'
        ⟨rep xs Pc (Term.substL θ r) B', s'⟩ →
      fresh r zs →
      OwnRule13 fresh P i xs Pc S r B ℓ
        { S with Φ := Φ', M := M',
                 T := setAt S.T i (some ⟨rep xs Pc (Term.substL θ r) B', s'⟩) }
        (Term.substL θ r) B'
  | spawn {S : State13} {r : List Term} {q : Ref} {es : List Actual} {B : Proc} {j : Ident} :
      S.T i = some ⟨rep xs Pc r (.act (.spawn q es) B), .run⟩ → ¬ Doomed S i → S.T j = none →
      OwnRule13 fresh P i xs Pc S r (.act (.spawn q es) B) .tau
        { S with T := setAt (setAt S.T i (some ⟨rep xs Pc r B, .run⟩)) j
                   (some ⟨.act (.call q es) .nil, .run⟩),
                 grp := setAt S.grp j (S.grp i) } r B
  | group {S : State13} {r : List Term} {φ : Name} {q : Ref} {es : List Actual} {B : Proc}
      {j : Ident} {h : GName} :
      S.T i = some ⟨rep xs Pc r (.act (.group (.fut φ) q es) B), .run⟩ → ¬ Doomed S i →
      S.T j = none → S.G h = none →
      OwnRule13 fresh P i xs Pc S r (.act (.group (.fut φ) q es) B) .tau
        { S with T := setAt (setAt S.T i (some ⟨rep xs Pc r B, .run⟩)) j
                   (some ⟨.act (.call q es) .nil, .run⟩),
                 G := setAt S.G h (some ⟨S.grp i, φ, none⟩),
                 grp := setAt S.grp j (some h) } r B
  | wakeDoomed {S : State13} {r : List Term} {B : Proc} {s : Status} :
      S.T i = some ⟨rep xs Pc r B, s⟩ →
      (∃ φ, s = .waitf φ) ∨ (∃ c, s = .waitc c) ∨ (∃ c, s = .blk c) → Doomed S i →
      OwnRule13 fresh P i xs Pc S r B .tau
        { S with T := setAt S.T i (some ⟨rep xs Pc r B, .run⟩) } r B

/-- The freshness convention: what a step introduces is fresh for the tuple. -/
def FreshTuple (r : List Term) (zs : List Var) : Prop := ∀ z, z ∈ zs → z ∉ Term.varsL r

/-- Freshness for the represented continuation `P[x̄ ↦ r̄]`, as every step has it. -/
def FreshCont (xs : List Var) (Pc : Proc) (r : List Term) (zs : List Var) : Prop :=
  ∀ z, z ∈ zs → z ∉ (Pc.subst (Subst.zip xs r)).vars

/-- A **step of the tracked task**: a rule under the freshness convention, then settling. -/
def OwnStep13 (P : Program) (i : Ident) (xs : List Var) (Pc : Proc) (S : State13)
    (r : List Term) (B : Proc) (ℓ : Label13) (S' : State13) (r' : List Term) (B' : Proc) :
    Prop :=
  ∃ S'', OwnRule13 FreshTuple P i xs Pc S r B ℓ S'' r' B' ∧ S' = settle S''

theorem OwnRule13.rule {fresh : List Term → List Var → Prop} {P : Program} {i : Ident}
    {xs : List Var} {Pc : Proc} {S S' : State13} {r r' : List Term} {B B' : Proc} {ℓ : Label13}
    (h : OwnRule13 fresh P i xs Pc S r B ℓ S' r' B') : Rule13 P S ℓ i S' := by
  cases h with
  | «local» hi hd _ hl _ => exact .local hi hd hl
  | spawn hi hd hj => exact .spawn hi hd hj
  | group hi hd hj hG => exact .group hi hd hj hG
  | wakeDoomed hi hs hd => exact .wakeDoomed hi hs hd

/-- A step of the tracked task is a step of the state. -/
theorem OwnStep13.tstep {P : Program} {i : Ident} {xs : List Var} {Pc : Proc} {S S' : State13}
    {r r' : List Term} {B B' : Proc} {ℓ : Label13} (h : OwnStep13 P i xs Pc S r B ℓ S' r' B') :
    TStep13 P S ℓ i S' := by
  obtain ⟨S'', hr, e⟩ := h
  exact ⟨S'', hr.rule, e⟩

/-- **A doomed task does not return**: a step of it that is not R-KILL leaves the tracked call
as it is. -/
theorem OwnStep13.doomed {P : Program} {i : Ident} {xs : List Var} {Pc : Proc} {S S' : State13}
    {r r' : List Term} {B B' : Proc} {ℓ : Label13} (h : OwnStep13 P i xs Pc S r B ℓ S' r' B')
    (hd : Doomed S i) : r' = r ∧ B' = B := by
  obtain ⟨S'', hr, _⟩ := h
  cases hr with
  | «local» _ hn _ _ _ => exact absurd hd hn
  | spawn _ hn _ => exact absurd hd hn
  | group _ hn _ _ => exact absurd hd hn
  | wakeDoomed _ _ _ => exact ⟨rfl, rfl⟩

/-- A **tracked execution prefix** of v0.13: steps of other tasks, and steps of `i` that carry
the tracked call along. -/
inductive TExec13 (P : Program) (i : Ident) (xs : List Var) (Pc : Proc) :
    State13 → List Term → Proc → State13 → List Term → Proc → Prop where
  | refl {S : State13} {r : List Term} {B : Proc} : TExec13 P i xs Pc S r B S r B
  | other {S S₁ S₂ : State13} {ℓ : Label13} {j : Ident} {r r₂ : List Term} {B B₂ : Proc} :
      TStep13 P S ℓ j S₁ → j ≠ i → TExec13 P i xs Pc S₁ r B S₂ r₂ B₂ →
      TExec13 P i xs Pc S r B S₂ r₂ B₂
  | own {S S₁ S₂ : State13} {ℓ : Label13} {r r₁ r₂ : List Term} {B B₁ B₂ : Proc} :
      OwnStep13 P i xs Pc S r B ℓ S₁ r₁ B₁ → TExec13 P i xs Pc S₁ r₁ B₁ S₂ r₂ B₂ →
      TExec13 P i xs Pc S r B S₂ r₂ B₂

/-- A tracked execution prefix is an execution prefix. -/
theorem TExec13.star {P : Program} {i : Ident} {xs : List Var} {Pc : Proc} {S S' : State13}
    {r r' : List Term} {B B' : Proc} (h : TExec13 P i xs Pc S r B S' r' B') :
    Star (fun S₁ S₂ => ∃ ℓ, Step13 P S₁ ℓ (some S₂)) S S' := by
  induction h with
  | refl => exact .refl
  | other hs _ _ ih => exact Star.trans (Star.single ⟨_, .task hs⟩) ih
  | own ho _ ih => exact Star.trans (Star.single ⟨_, .task ho.tstep⟩) ih

/-- A step of another task leaves task `i` as it is. -/
theorem TStep13.other_unchanged {P : Program} {S S' : State13} {ℓ : Label13} {i a : Ident}
    {t : Task} (hi : S.T i = some t) (hs : TStep13 P S ℓ a S') (ha : a ≠ i) :
    S'.T i = some t := by
  obtain ⟨S'', hr, rfl⟩ := hs
  show S''.T i = some t
  have hia : i ≠ a := fun e => ha e.symm
  have hne : ∀ j, S.T j = none → i ≠ j := fun j hj e => by
    subst e
    rw [hi] at hj
    cases hj
  cases hr with
  | «local» _ _ _ => simp [setAt, hia, hi]
  | done _ _ => simp [setAt, hia, hi]
  | par _ _ hj hk _ => simp [setAt, hia, hne _ hj, hne _ hk, hi]
  | spawn _ _ hj => simp [setAt, hia, hne _ hj, hi]
  | group _ _ hj _ => simp [setAt, hia, hne _ hj, hi]
  | error _ _ _ _ => simp [setAt, hia, hi]
  | caught _ _ _ _ => simp [setAt, hia, hi]
  | wakeDoomed _ _ _ => simp [setAt, hia, hi]
  | kill _ _ _ => simp [setAt, hia, hi]

end StreamLog
