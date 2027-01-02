/-
StreamLog v0.13.14, §3.1: **whether two states are the same up to names, decided**.

An exploration goes on from one of two states that are the same up to renaming, and leaves the other. `FState.alike` says whether two states
are, with the maps that somebody else has found: it only compares. Where it says yes, there are bijections with `Iso` (`alike_sound`).

Processes hold the type instances of their calls, which are functions on the type parameters. They are compared on a list of parameters, which
is enough if every instance has the same type for all others (`Inst.On`); the steps keep that (`step13_instOn`). A running program has closed
instances only (§4.1), so this type is `int`. In the clauses as written a parameter may also stand for itself (`Inst.Within`).
-/
import StreamLog.Mates13

namespace StreamLog

/-! ### Instances that change few parameters -/

/-- `σ` has `int` for every type parameter that is not in the list, as an instance in a running program, which is closed. -/
def Inst.On (ps : List TParam) (σ : Inst) : Prop := ∀ π, π ∉ ps → σ π = .base .int

/-- `σ` has `int` for a type parameter that is not in the list, or leaves it alone, as an instance in a clause as written. -/
def Inst.Within (ps : List TParam) (σ : Inst) : Prop := ∀ π, π ∉ ps → σ π = .param π ∨ σ π = .base .int

theorem Inst.On.within {ps : List TParam} {σ : Inst} (h : σ.On ps) : σ.Within ps := fun π hπ => .inr (h π hπ)

def Inst.same (ps : List TParam) (σ σ' : Inst) : Bool := ps.all (fun π => decide (σ π = σ' π))

theorem Inst.same_sound {ps : List TParam} {σ σ' : Inst} (h : Inst.same ps σ σ' = true) (h₁ : σ.On ps) (h₂ : σ'.On ps) : σ = σ' := by
  funext π
  by_cases hπ : π ∈ ps
  · exact of_decide_eq_true (List.all_eq_true.mp h π hπ)
  · rw [h₁ π hπ, h₂ π hπ]

theorem Inst.Within.comp {ps : List TParam} {σ σ' : Inst} (h : σ'.Within ps) (hσ : σ.On ps) : (σ'.comp σ).On ps := fun π hπ => by
  show (σ' π).isubst σ = _
  rcases h π hπ with h | h
  · rw [h]; exact hσ π hπ
  · rw [h]; rfl

theorem Inst.Within.id (ps : List TParam) : Inst.id.Within ps := fun _ _ => .inl rfl

/-! ### The instances in a process and in a goal -/

def PredSym.refs : PredSym → List Ref
  | .user r => [r]
  | .builtin _ => []

/-- What an action calls or asks, with the instance. -/
def Action.refs : Action → List Ref
  | .call q _ | .spawn q _ | .group _ q _ => [q]
  | .once p _ | .all _ _ _ p _ => p.refs
  | _ => []

def Proc.refs : Proc → List Ref
  | .nil => []
  | .act a P => a.refs ++ P.refs
  | .ite p _ P Q => p.refs ++ (P.refs ++ Q.refs)
  | .par P Q | .on _ _ _ P Q => P.refs ++ Q.refs
  | .newc _ _ _ P | .newf _ _ P | .ex _ _ P | .recvc _ _ _ P | .newce _ _ _ _ _ P => P.refs

def Goal.refs : Goal → List Ref
  | .nil => []
  | .unify _ _ G | .ex _ _ G => G.refs
  | .call p _ G | .neg p _ G | .agg _ _ _ p _ G => p.refs ++ G.refs

theorem Action.refs_subst (θ : Subst) (a : Action) : (a.subst θ).refs = a.refs := by cases a <;> rfl
theorem Action.refs_csubst (κ : CapSubst) (a : Action) : (a.csubst κ).refs = a.refs := by cases a <;> rfl
theorem Action.refs_ren (ρ ν : Ren) (a : Action) : (a.ren ρ ν).refs = a.refs := by cases a <;> rfl
theorem PredSym.refs_tsubst (σ : Inst) (p : PredSym) : (p.tsubst σ).refs = p.refs.map (Ref.tsubst σ) := by cases p <;> rfl
theorem Action.refs_tsubst (σ : Inst) (a : Action) : (a.tsubst σ).refs = a.refs.map (Ref.tsubst σ) := by
  cases a <;> first | rfl | exact PredSym.refs_tsubst σ _

theorem Proc.refs_subst : ∀ (P : Proc) (θ : Subst), (P.subst θ).refs = P.refs
  | .nil, _ => rfl
  | .act a P, θ => by simp only [Proc.subst, Proc.refs, a.refs_subst, Proc.refs_subst P]
  | .ite _ _ P Q, θ | .par P Q, θ | .on _ _ _ P Q, θ => by simp only [Proc.subst, Proc.refs, Proc.refs_subst P, Proc.refs_subst Q]
  | .newc _ _ _ P, _ | .newf _ _ P, _ | .ex _ _ P, _ | .recvc _ _ _ P, _ | .newce _ _ _ _ _ P, _ => Proc.refs_subst P _

theorem Proc.refs_csubst : ∀ (P : Proc) (κ : CapSubst), (P.csubst κ).refs = P.refs
  | .nil, _ => rfl
  | .act a P, κ => by simp only [Proc.csubst, Proc.refs, a.refs_csubst, Proc.refs_csubst P]
  | .ite _ _ P Q, κ | .par P Q, κ | .on _ _ _ P Q, κ => by simp only [Proc.csubst, Proc.refs, Proc.refs_csubst P, Proc.refs_csubst Q]
  | .newc _ _ _ P, _ | .newf _ _ P, _ | .ex _ _ P, _ | .recvc _ _ _ P, _ | .newce _ _ _ _ _ P, _ => Proc.refs_csubst P _

theorem Proc.refs_ren (ρ ν : Ren) : ∀ P : Proc, (P.ren ρ ν).refs = P.refs
  | .nil => rfl
  | .act a P => by simp only [Proc.ren, Proc.refs, a.refs_ren, Proc.refs_ren ρ ν P]
  | .ite _ _ P Q | .par P Q | .on _ _ _ P Q => by simp only [Proc.ren, Proc.refs, Proc.refs_ren ρ ν P, Proc.refs_ren ρ ν Q]
  | .newc _ _ _ P | .newf _ _ P | .ex _ _ P | .recvc _ _ _ P | .newce _ _ _ _ _ P => Proc.refs_ren ρ ν P

theorem Proc.refs_tsubst (σ : Inst) : ∀ P : Proc, (P.tsubst σ).refs = P.refs.map (Ref.tsubst σ)
  | .nil => rfl
  | .act a P => by simp only [Proc.tsubst, Proc.refs, a.refs_tsubst, Proc.refs_tsubst σ P, List.map_append]
  | .ite p _ P Q => by
    simp only [Proc.tsubst, Proc.refs, PredSym.refs_tsubst, Proc.refs_tsubst σ P, Proc.refs_tsubst σ Q, List.map_append]
  | .par P Q | .on _ _ _ P Q => by simp only [Proc.tsubst, Proc.refs, Proc.refs_tsubst σ P, Proc.refs_tsubst σ Q, List.map_append]
  | .newc _ _ _ P | .newf _ _ P | .ex _ _ P | .recvc _ _ _ P | .newce _ _ _ _ _ P => Proc.refs_tsubst σ P

theorem Proc.refs_thread (Q : Proc) {q : Ref} : ∀ B : Proc, q ∈ (B ▹ Q).refs → q ∈ B.refs ∨ q ∈ Q.refs
  | .nil, h => .inr h
  | .act a B, h => by
    simp only [Proc.thread, Proc.refs, List.mem_append] at h ⊢
    rcases h with h | h
    · exact .inl (.inl h)
    · exact (Proc.refs_thread Q B h).imp .inr id
  | .ite p _ B₁ B₂, h => by
    simp only [Proc.thread, Proc.refs, List.mem_append] at h ⊢
    rcases h with h | h | h
    · exact .inl (.inl h)
    · exact (Proc.refs_thread Q B₁ h).imp (fun h => .inr (.inl h)) id
    · exact (Proc.refs_thread Q B₂ h).imp (fun h => .inr (.inr h)) id
  | .on _ _ _ B₁ B₂, h => by
    simp only [Proc.thread, Proc.refs, List.mem_append] at h ⊢
    rcases h with h | h
    · exact (Proc.refs_thread Q B₁ h).imp .inl id
    · exact (Proc.refs_thread Q B₂ h).imp .inr id
  | .par _ _, h => .inl h
  | .newc _ _ _ B, h | .newf _ _ B, h | .ex _ _ B, h | .recvc _ _ _ B, h | .newce _ _ _ _ _ B, h => Proc.refs_thread Q B h

theorem Goal.refs_subst : ∀ (G : Goal) (θ : Subst), (G.subst θ).refs = G.refs
  | .nil, _ => rfl
  | .unify _ _ G, _ | .ex _ _ G, _ => Goal.refs_subst G _
  | .call _ _ G, _ | .neg _ _ G, _ | .agg _ _ _ _ _ G, _ => by simp only [Goal.subst, Goal.refs, Goal.refs_subst G]

theorem Goal.refs_ren (ρ ν : Ren) : ∀ G : Goal, (G.ren ρ ν).refs = G.refs
  | .nil => rfl
  | .unify _ _ G | .ex _ _ G => Goal.refs_ren ρ ν G
  | .call _ _ G | .neg _ _ G | .agg _ _ _ _ _ G => by simp only [Goal.ren, Goal.refs, Goal.refs_ren ρ ν G]

theorem Goal.refs_tsubst (σ : Inst) : ∀ G : Goal, (G.tsubst σ).refs = G.refs.map (Ref.tsubst σ)
  | .nil => rfl
  | .unify _ _ G | .ex _ _ G => Goal.refs_tsubst σ G
  | .call _ _ G | .neg _ _ G | .agg _ _ _ _ _ G => by
    simp only [Goal.tsubst, Goal.refs, PredSym.refs_tsubst, Goal.refs_tsubst σ G, List.map_append]

theorem Goal.refs_thread (G : Goal) : ∀ B : Goal, (B ▹ₚ G).refs = B.refs ++ G.refs
  | .nil => rfl
  | .unify _ _ B | .ex _ _ B => Goal.refs_thread G B
  | .call _ _ B | .neg _ _ B | .agg _ _ _ _ _ B => by simp only [Goal.thread, Goal.refs, Goal.refs_thread G B, List.append_assoc]

theorem Goal.refs_eqs : ∀ (ts ws : List Term) (G : Goal), (Goal.eqs ts ws G).refs = G.refs
  | _ :: ts, _ :: ws, G => Goal.refs_eqs ts ws G
  | [], _, _ | _ :: _, [], _ => rfl

/-! ### The steps keep them -/

def refsOn (ps : List TParam) (l : List Ref) : Prop := ∀ q, q ∈ l → q.inst.On ps

def refsWithin (ps : List TParam) (l : List Ref) : Prop := ∀ q, q ∈ l → q.inst.Within ps

theorem refsOn.within {ps : List TParam} {l : List Ref} (h : refsOn ps l) : refsWithin ps l := fun q hq => (h q hq).within

theorem refsWithin.left {ps : List TParam} {l l' : List Ref} (h : refsWithin ps (l ++ l')) : refsWithin ps l :=
  fun q hq => h q (List.mem_append_left _ hq)

theorem refsWithin.right {ps : List TParam} {l l' : List Ref} (h : refsWithin ps (l ++ l')) : refsWithin ps l' :=
  fun q hq => h q (List.mem_append_right _ hq)

/-- The clauses of the program have other types for these parameters only. -/
structure Program.InstOn (P : Program) (cls : Sym → List (List Var × Goal)) (ps : List TParam) : Prop where
  pred : ∀ p c, c ∈ cls p → refsWithin ps c.2.refs
  proc : ∀ q ys B, P.D.procClause q = some (ys, B) → refsWithin ps B.refs

def Task.InstOn (ps : List TParam) (t : Task) : Prop :=
  refsOn ps t.proc.refs ∧ ∀ Ξ A, t.st = .srch Ξ A → ∀ b, b ∈ Ξ → refsOn ps b.2.refs

def State13.InstOn (ps : List TParam) (S : State13) : Prop := ∀ i t, S.T i = some t → t.InstOn ps

section Keep

variable {P : Program} {cls : Sym → List (List Var × Goal)} {ps : List TParam}

theorem refsOn.append {l l' : List Ref} (h : refsOn ps l) (h' : refsOn ps l') : refsOn ps (l ++ l') :=
  fun q hq => (List.mem_append.mp hq).elim (h q) (h' q)

theorem refsOn.left {l l' : List Ref} (h : refsOn ps (l ++ l')) : refsOn ps l := fun q hq => h q (List.mem_append_left _ hq)

theorem refsOn.right {l l' : List Ref} (h : refsOn ps (l ++ l')) : refsOn ps l' := fun q hq => h q (List.mem_append_right _ hq)

theorem refsWithin.tsubst {l : List Ref} (h : refsWithin ps l) {σ : Inst} (hσ : σ.On ps) : refsOn ps (l.map (Ref.tsubst σ)) := by
  intro q hq
  obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
  exact (h q₀ hq₀).comp hσ

/-- A variant of a clause of `p`, at an instance that changes only these parameters. -/
theorem variant_refs (hpred : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs) (hI : P.InstOn cls ps) {p : Ref}
    {cs : List (List Var × Goal)} (h : P.predVariants p cs) (hp : p.inst.On ps) : ∀ c, c ∈ cs → refsOn ps c.2.refs := by
  intro c hc
  obtain ⟨_, _, hl⟩ := (hpred p cs).mp h
  obtain ⟨c₀, hc₀, ρ, ν, rfl⟩ := hl.mem c hc
  show refsOn ps ((c₀.2.ren ρ ν).tsubst p.inst).refs
  rw [Goal.refs_tsubst, Goal.refs_ren]
  exact (hI.pred _ c₀ hc₀).tsubst hp

theorem sstep_refs (hpred : ∀ p cs, P.predVariants p cs ↔ clauseVariants P.D cls p cs) (hI : P.InstOn cls ps) {Ξ Ξ' : Stack}
    (h : SStep P Ξ Ξ') (hΞ : ∀ b, b ∈ Ξ → refsOn ps b.2.refs) : ∀ b, b ∈ Ξ' → refsOn ps b.2.refs := by
  have tail : ∀ {c : Branch} {R : Stack}, (∀ b, b ∈ c :: R → refsOn ps b.2.refs) → ∀ b, b ∈ R → refsOn ps b.2.refs :=
    fun h b hb => h b (List.mem_cons_of_mem _ hb)
  have cons : ∀ {c : Branch} {R : Stack}, refsOn ps c.2.refs → (∀ b, b ∈ R → refsOn ps b.2.refs) → ∀ b, b ∈ c :: R → refsOn ps b.2.refs :=
    fun h h' b hb => (List.mem_cons.mp hb).elim (fun e => e ▸ h) (h' b)
  have head := fun (c : Branch) (R : Stack) (h : ∀ b, b ∈ c :: R → refsOn ps b.2.refs) => h c List.mem_cons_self
  cases h with
  | unify => exact cons (by show refsOn ps (Goal.subst _ _).refs; rw [Goal.refs_subst]; exact head _ _ hΞ) (tail hΞ)
  | fail => exact tail hΞ
  | ex => exact cons (by show refsOn ps (Goal.subst _ _).refs; rw [Goal.refs_subst]; exact head _ _ hΞ) (tail hΞ)
  | @call r p ū G R cs hcs _ =>
    have h₀ : refsOn ps ([p] ++ G.refs) := head _ _ hΞ
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
      show refsOn ps (Goal.subst _ _).refs
      rw [Goal.refs_subst, Goal.refs_thread]
      exact (variant_refs hpred hI hcs (h₀ p List.mem_cons_self) c hc).append h₀.right
    · exact tail hΞ b hb
  | builtin =>
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨w, _, rfl⟩ := List.mem_map.mp hb
      show refsOn ps (Goal.eqs _ _ _).refs
      rw [Goal.refs_eqs]
      exact head _ _ hΞ
    · exact tail hΞ b hb
  | notYes => exact tail hΞ
  | notNo => exact cons (refsOn.right (head _ _ hΞ)) (tail hΞ)
  | notDiv => exact hΞ
  | aggVal => exact cons (refsOn.right (head _ _ hΞ)) (tail hΞ)
  | aggNone => exact tail hΞ
  | aggDiv => exact hΞ

/-- What a task leaves that only goes on in its process. -/
theorem Task.InstOn.run {Q : Proc} (h : refsOn ps Q.refs) : Task.InstOn ps ⟨Q, .run⟩ := ⟨h, fun _ _ e => by cases e⟩

theorem Proc.sendView_refs {Q₀ Q : Proc} {k t : Term} {ws : List Cap} (hv : Q₀.sendView = some (k, t, ws, Q)) (h : refsOn ps Q₀.refs) :
    refsOn ps Q.refs := by
  unfold Proc.sendView at hv
  split at hv <;> cases hv <;> exact refsOn.right h

theorem Proc.recvView_refs {Q₀ Q : Proc} {k : Term} {x : Var} {ys : List Var} (hv : Q₀.recvView = some (k, x, ys, Q))
    (h : refsOn ps Q₀.refs) : refsOn ps Q.refs := by
  unfold Proc.recvView at hv
  split at hv <;> cases hv
  · exact refsOn.right h
  · exact h

theorem lstep_instOn {cls : Sym → List (List Var × Goal)} (hF : P.Fixed cls) (hI : P.InstOn cls ps) {S : State13} {o : Name → Prop}
    {t t' : Task} {ℓ : Label13} {Φ' : FStore} {M' : Name → Option MBox} (hl : LStep13 P S o t ℓ Φ' M' t') (h : t.InstOn ps) : t'.InstOn ps := by
  obtain ⟨h, hst⟩ := h
  have sub : ∀ {Q : Proc} {θ : Subst}, refsOn ps Q.refs → refsOn ps (Q.subst θ).refs := fun h => by rw [Proc.refs_subst]; exact h
  have csub : ∀ {Q : Proc} {κ : CapSubst}, refsOn ps Q.refs → refsOn ps (Q.csubst κ).refs := fun h => by rw [Proc.refs_csubst]; exact h
  have same : ∀ {Q : Proc} {s : Status}, refsOn ps Q.refs → (∀ Ξ A, s ≠ .srch Ξ A) → Task.InstOn ps ⟨Q, s⟩ :=
    fun h hs => ⟨h, fun Ξ A e => (hs Ξ A e).elim⟩
  cases hl with
  | newc | newce | newf => exact .run h
  | ex => exact .run (sub h)
  | unify => exact .run (sub h.right)
  | send hv | out hv => exact .run (Proc.sendView_refs hv h)
  | sendBlk | recvEmpty | onEmpty | waitSusp => exact same h (by intro _ _ e; cases e)
  | recv hv => exact .run (csub (sub (Proc.recvView_refs hv h)))
  | inp hv => exact .run (sub (Proc.recvView_refs hv h))
  | onRecv => exact .run (csub (sub h.left))
  | onEnd => exact .run h.right
  | onIn => exact .run (sub h.left)
  | bind => exact .run h.right
  | waitReady => exact .run (sub h.right)
  | wakeF | wakeC | wakeB => exact .run h
  | @proc q es Q ys B hv _ _ =>
    refine .run (csub (sub (fun r hr => ?_)))
    rcases Proc.refs_thread Q B hr with hr | hr
    · obtain ⟨_, _, ys₀, B₀, hc, ρ, ν, _, _, rfl⟩ := (hF.procs q ys B).mp hv
      rw [Proc.refs_tsubst, Proc.refs_ren] at hr
      exact (hI.proc _ _ _ hc).tsubst (h q (List.mem_append_left _ (by simp [Action.refs]))) r hr
    · exact h.right r hr
  | @query H p ū ot hq =>
    refine ⟨h, fun Ξ A e b hb => ?_⟩
    cases e
    cases List.mem_singleton.mp hb
    show refsOn ps (p.refs ++ [])
    rw [List.append_nil]
    cases hq with
    | once => exact refsOn.left (l' := Proc.refs _) h
    | ite => exact refsOn.left h
    | all => exact refsOn.left (l' := Proc.refs _) h
  | search _ hs => exact ⟨h, fun Ξ A e => by cases e; exact sstep_refs hF.preds hI hs (hst _ _ rfl)⟩
  | onceYes => exact .run (sub h.right)
  | ifYes => exact .run (sub h.right.left)
  | ifNo => exact .run h.right.right
  | allAns => exact ⟨h, fun Ξ A e b hb => by cases e; exact hst _ _ rfl b (List.mem_cons_of_mem _ hb)⟩
  | allDone => exact .run (sub h.right)
  | bulkAll => exact .run (sub h.right)

theorem setAt_instOn {T : Tasks} (hT : ∀ i t, T i = some t → t.InstOn ps) {n : Ident} {o : Option Task} (ho : ∀ t, o = some t → t.InstOn ps) :
    ∀ i t, setAt T n o i = some t → t.InstOn ps := by
  intro i t hi
  by_cases h : i = n
  · rw [h, setAt_same] at hi; exact ho t hi
  · rw [setAt_other _ _ h] at hi; exact hT i t hi

/-- **A step keeps it that the instances change only the parameters of the program.** -/
theorem step13_instOn {cls : Sym → List (List Var × Goal)} (hF : P.Fixed cls) (hI : P.InstOn cls ps) {S S' : State13} {ℓ : Label13}
    {i : Ident} (hs : TStep13 P S ℓ i S') (h : S.InstOn ps) : S'.InstOn ps := by
  obtain ⟨U, hr, rfl⟩ := hs
  show ∀ i t, U.T i = some t → t.InstOn ps
  cases hr with
  | «local» hi _ hl => exact setAt_instOn h (fun t' e => by cases e; exact lstep_instOn hF hI hl (h _ _ hi))
  | done | error | caught | kill => exact setAt_instOn h (fun _ e => by cases e)
  | par hi _ _ _ _ =>
    have hp := (h _ _ hi).1
    exact setAt_instOn (setAt_instOn (setAt_instOn h (fun _ e => by cases e)) (fun t e => by cases e; exact .run (refsOn.left hp)))
      (fun t e => by cases e; exact .run (refsOn.right hp))
  | spawn hi _ _ | group hi _ _ _ =>
    have hp := (h _ _ hi).1
    exact setAt_instOn (setAt_instOn h (fun t e => by cases e; exact .run (refsOn.right hp)))
      (fun t e => by cases e; exact .run (fun q hq => hp q (List.mem_append_left _ (by simpa [Proc.refs, Action.refs] using hq))))
  | wakeDoomed hi _ _ => exact setAt_instOn h (fun t' e => by cases e; exact .run (h _ _ hi).1)

theorem initial_instOn {P₀ : Proc} (h : refsOn ps P₀.refs) (i₀ : Ident) : (State13.initial P₀ i₀).InstOn ps :=
  setAt_instOn (fun _ _ e => by cases e) (fun t e => by cases e; exact .run h)

end Keep

/-! ### Equal but for the instances, which are compared on the parameters -/

deriving instance DecidableEq for Actual
deriving instance DecidableEq for FutVal
deriving instance DecidableEq for Msg
deriving instance DecidableEq for MBox
deriving instance DecidableEq for GEntry

section Eqv

variable (ps : List TParam)

def Ref.eqv (r r' : Ref) : Bool := decide (r.sym = r'.sym) && Inst.same ps r.inst r'.inst

def PredSym.eqv : PredSym → PredSym → Bool
  | .user r, .user r' => r.eqv ps r'
  | .builtin b, .builtin b' => decide (b = b')
  | _, _ => false

def Action.eqv : Action → Action → Bool
  | .send k t, .send k' t' => decide (k = k' ∧ t = t')
  | .recv k x, .recv k' x' => decide (k = k' ∧ x = x')
  | .unify t u, .unify t' u' => decide (t = t' ∧ u = u')
  | .bind w t, .bind w' t' => decide (w = w' ∧ t = t')
  | .wait k x, .wait k' x' => decide (k = k' ∧ x = x')
  | .call q es, .call q' es' => q.eqv ps q' && decide (es = es')
  | .spawn q es, .spawn q' es' => q.eqv ps q' && decide (es = es')
  | .once p ts, .once p' ts' => p.eqv ps p' && decide (ts = ts')
  | .all kd d t p ts, .all kd' d' t' p' ts' => p.eqv ps p' && decide (kd = kd' ∧ d = d' ∧ t = t' ∧ ts = ts')
  | .sendc k t ws, .sendc k' t' ws' => decide (k = k' ∧ t = t' ∧ ws = ws')
  | .group w q es, .group w' q' es' => q.eqv ps q' && decide (w = w' ∧ es = es')
  | _, _ => false

def Proc.eqv : Proc → Proc → Bool
  | .nil, .nil => true
  | .act a P, .act a' P' => a.eqv ps a' && P.eqv P'
  | .ite p ts P Q, .ite p' ts' P' Q' => p.eqv ps p' && decide (ts = ts') && P.eqv P' && Q.eqv Q'
  | .par P Q, .par P' Q' => P.eqv P' && Q.eqv Q'
  | .newc c τ κ P, .newc c' τ' κ' P' => decide (c = c' ∧ τ = τ' ∧ κ = κ') && P.eqv P'
  | .newf c τ P, .newf c' τ' P' => decide (c = c' ∧ τ = τ') && P.eqv P'
  | .ex x τ P, .ex x' τ' P' => decide (x = x' ∧ τ = τ') && P.eqv P'
  | .recvc k x ys P, .recvc k' x' ys' P' => decide (k = k' ∧ x = x' ∧ ys = ys') && P.eqv P'
  | .on k x ys P Q, .on k' x' ys' P' Q' => decide (k = k' ∧ x = x' ∧ ys = ys') && P.eqv P' && Q.eqv Q'
  | .newce c cp cm τ κ P, .newce c' cp' cm' τ' κ' P' => decide (c = c' ∧ cp = cp' ∧ cm = cm' ∧ τ = τ' ∧ κ = κ') && P.eqv P'
  | _, _ => false

def Goal.eqv : Goal → Goal → Bool
  | .nil, .nil => true
  | .unify t u G, .unify t' u' G' => decide (t = t' ∧ u = u') && G.eqv G'
  | .call p ts G, .call p' ts' G' => p.eqv ps p' && decide (ts = ts') && G.eqv G'
  | .ex x τ G, .ex x' τ' G' => decide (x = x' ∧ τ = τ') && G.eqv G'
  | .neg p ts G, .neg p' ts' G' => p.eqv ps p' && decide (ts = ts') && G.eqv G'
  | .agg k d zs p ts G, .agg k' d' zs' p' ts' G' => p.eqv ps p' && decide (k = k' ∧ d = d' ∧ zs = zs' ∧ ts = ts') && G.eqv G'
  | _, _ => false

end Eqv

section EqvSound

variable {ps : List TParam}

theorem Ref.eqv_sound {r r' : Ref} (h : r.eqv ps r' = true) (h₁ : r.inst.On ps) (h₂ : r'.inst.On ps) : r = r' := by
  obtain ⟨s, σ⟩ := r
  obtain ⟨s', σ'⟩ := r'
  simp only [Ref.eqv, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨rfl, hi⟩ := h
  rw [Inst.same_sound hi h₁ h₂]

theorem PredSym.eqv_sound {p p' : PredSym} (h : p.eqv ps p' = true) (h₁ : refsOn ps p.refs) (h₂ : refsOn ps p'.refs) : p = p' := by
  cases p <;> cases p' <;> first | (simp only [PredSym.eqv, Bool.false_eq_true] at h; done) | skip
  · simp only [PredSym.eqv, decide_eq_true_eq] at h; rw [h]
  · rw [Ref.eqv_sound h (h₁ _ List.mem_cons_self) (h₂ _ List.mem_cons_self)]

theorem Action.eqv_sound {a a' : Action} (h : a.eqv ps a' = true) (h₁ : refsOn ps a.refs) (h₂ : refsOn ps a'.refs) : a = a' := by
  cases a <;> cases a' <;> first | (simp only [Action.eqv, Bool.false_eq_true] at h; done) | skip
  all_goals simp only [Action.eqv, Bool.and_eq_true, decide_eq_true_eq] at h
  · rw [h.1, h.2]
  · rw [h.1, h.2]
  · rw [h.1, h.2]
  · rw [h.1, h.2]
  · rw [h.1, h.2]
  · rw [Ref.eqv_sound h.1 (h₁ _ List.mem_cons_self) (h₂ _ List.mem_cons_self), h.2]
  · rw [Ref.eqv_sound h.1 (h₁ _ List.mem_cons_self) (h₂ _ List.mem_cons_self), h.2]
  · rw [PredSym.eqv_sound h.1 h₁ h₂, h.2]
  · rw [PredSym.eqv_sound h.1 h₁ h₂, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]
  · rw [h.1, h.2.1, h.2.2]
  · rw [Ref.eqv_sound h.1 (h₁ _ List.mem_cons_self) (h₂ _ List.mem_cons_self), h.2.1, h.2.2]

theorem Proc.eqv_sound : ∀ {P P' : Proc}, P.eqv ps P' = true → refsOn ps P.refs → refsOn ps P'.refs → P = P' := by
  intro P
  induction P with
  | nil => intro P' h _ _; cases P' <;> first | rfl | (simp only [Proc.eqv, Bool.false_eq_true] at h; done)
  | act a P ih =>
    intro P' h h₁ h₂
    cases P' <;> first | (simp only [Proc.eqv, Bool.false_eq_true] at h; done) | skip
    simp only [Proc.eqv, Bool.and_eq_true] at h
    rw [Action.eqv_sound h.1 (refsOn.left h₁) (refsOn.left h₂), ih h.2 (refsOn.right h₁) (refsOn.right h₂)]
  | ite p ts P Q ih₁ ih₂ =>
    intro P' h h₁ h₂
    cases P' <;> first | (simp only [Proc.eqv, Bool.false_eq_true] at h; done) | skip
    simp only [Proc.eqv, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [PredSym.eqv_sound h.1.1.1 (refsOn.left h₁) (refsOn.left h₂), h.1.1.2, ih₁ h.1.2 (refsOn.left (refsOn.right h₁)) (refsOn.left (refsOn.right h₂)),
      ih₂ h.2 (refsOn.right (refsOn.right h₁)) (refsOn.right (refsOn.right h₂))]
  | par P Q ih₁ ih₂ =>
    intro P' h h₁ h₂
    cases P' <;> first | (simp only [Proc.eqv, Bool.false_eq_true] at h; done) | skip
    simp only [Proc.eqv, Bool.and_eq_true] at h
    rw [ih₁ h.1 (refsOn.left h₁) (refsOn.left h₂), ih₂ h.2 (refsOn.right h₁) (refsOn.right h₂)]
  | newc c τ κ P ih =>
    intro P' h h₁ h₂
    cases P' <;> first | (simp only [Proc.eqv, Bool.false_eq_true] at h; done) | skip
    simp only [Proc.eqv, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.1, h.1.2.1, h.1.2.2, ih h.2 h₁ h₂]
  | newf c τ P ih =>
    intro P' h h₁ h₂
    cases P' <;> first | (simp only [Proc.eqv, Bool.false_eq_true] at h; done) | skip
    simp only [Proc.eqv, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.1, h.1.2, ih h.2 h₁ h₂]
  | ex x τ P ih =>
    intro P' h h₁ h₂
    cases P' <;> first | (simp only [Proc.eqv, Bool.false_eq_true] at h; done) | skip
    simp only [Proc.eqv, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.1, h.1.2, ih h.2 h₁ h₂]
  | recvc k x ys P ih =>
    intro P' h h₁ h₂
    cases P' <;> first | (simp only [Proc.eqv, Bool.false_eq_true] at h; done) | skip
    simp only [Proc.eqv, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.1, h.1.2.1, h.1.2.2, ih h.2 h₁ h₂]
  | on k x ys P Q ih₁ ih₂ =>
    intro P' h h₁ h₂
    cases P' <;> first | (simp only [Proc.eqv, Bool.false_eq_true] at h; done) | skip
    simp only [Proc.eqv, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.1.1, h.1.1.2.1, h.1.1.2.2, ih₁ h.1.2 (refsOn.left h₁) (refsOn.left h₂), ih₂ h.2 (refsOn.right h₁) (refsOn.right h₂)]
  | newce c cp cm τ κ P ih =>
    intro P' h h₁ h₂
    cases P' <;> first | (simp only [Proc.eqv, Bool.false_eq_true] at h; done) | skip
    simp only [Proc.eqv, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2, ih h.2 h₁ h₂]

theorem Goal.eqv_sound : ∀ {G G' : Goal}, G.eqv ps G' = true → refsOn ps G.refs → refsOn ps G'.refs → G = G' := by
  intro G
  induction G with
  | nil => intro G' h _ _; cases G' <;> first | rfl | (simp only [Goal.eqv, Bool.false_eq_true] at h; done)
  | unify t u G ih =>
    intro G' h h₁ h₂
    cases G' <;> first | (simp only [Goal.eqv, Bool.false_eq_true] at h; done) | skip
    simp only [Goal.eqv, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.1, h.1.2, ih h.2 h₁ h₂]
  | ex x τ G ih =>
    intro G' h h₁ h₂
    cases G' <;> first | (simp only [Goal.eqv, Bool.false_eq_true] at h; done) | skip
    simp only [Goal.eqv, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.1, h.1.2, ih h.2 h₁ h₂]
  | call p ts G ih =>
    intro G' h h₁ h₂
    cases G' <;> first | (simp only [Goal.eqv, Bool.false_eq_true] at h; done) | skip
    simp only [Goal.eqv, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [PredSym.eqv_sound h.1.1 (refsOn.left h₁) (refsOn.left h₂), h.1.2, ih h.2 (refsOn.right h₁) (refsOn.right h₂)]
  | neg p ts G ih =>
    intro G' h h₁ h₂
    cases G' <;> first | (simp only [Goal.eqv, Bool.false_eq_true] at h; done) | skip
    simp only [Goal.eqv, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [PredSym.eqv_sound h.1.1 (refsOn.left h₁) (refsOn.left h₂), h.1.2, ih h.2 (refsOn.right h₁) (refsOn.right h₂)]
  | agg k d zs p ts G ih =>
    intro G' h h₁ h₂
    cases G' <;> first | (simp only [Goal.eqv, Bool.false_eq_true] at h; done) | skip
    simp only [Goal.eqv, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [PredSym.eqv_sound h.1.1 (refsOn.left h₁) (refsOn.left h₂), h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2,
      ih h.2 (refsOn.right h₁) (refsOn.right h₂)]

end EqvSound

/-! ### States -/

/-- A bijection that takes each first number to the second, if that can be: pair after pair. -/
def Ren.ofPairs : List (Nat × Nat) → Ren
  | [] => Ren.id
  | (x, y) :: l => (Ren.ofPairs l).comp (Ren.swap ((Ren.ofPairs l).f x) y)

/-- The maps that somebody hands over, for two states: of tasks, groups and names, and for each task of its variables, of its names, and
of the variables of each branch of its search. -/
structure Guide where
  d : Maps
  task : List (Ident × Ren × Ren × List Ren)

def Stack.alike (ps : List TParam) (ν : Ren) : List Ren → Stack → Stack → Bool
  | _, [], [] => true
  | π :: πs, b :: Ξ, b' :: Ξ' =>
    decide (b'.1 = b.1.map (Term.ren π ν)) && b'.2.eqv ps (b.2.ren π ν) && Stack.alike ps ν πs Ξ Ξ'
  | _, _, _ => false

def Status.alike (ps : List TParam) (ρ ν : Ren) (πs : List Ren) : Status → Status → Bool
  | .run, .run => true
  | .srch Ξ A, .srch Ξ' A' => Stack.alike ps ν πs Ξ Ξ' && decide (A' = A.map (Term.ren ρ ν))
  | .waitf φ, .waitf φ' => decide (φ' = ν.f φ)
  | .waitc c, .waitc c' => decide (c' = ν.f c)
  | .blk c, .blk c' => decide (c' = ν.f c)
  | _, _ => false

def Task.alike (ps : List TParam) (ν ρ β : Ren) (πs : List Ren) (t t' : Task) : Bool :=
  t.proc.fn.all (fun n => decide (β.f n = ν.f n)) && t'.proc.eqv ps (t.proc.ren ρ β) && t.st.alike ps ρ ν πs t'.st

/-- Two lists mean the same, up to `ν` on the keys and `r` on what they hold. -/
def storeAlike {α : Type} [DecidableEq α] (ν : Ren) (r : α → α) (l l' : List (Nat × α)) : Bool :=
  (l.map Prod.fst).all (fun n => decide (l'.lookup (ν.f n) = (l.lookup n).map r)) &&
    (l'.map Prod.fst).all (fun m => (l.lookup (ν.g m)).isSome)

/-- **Whether `S'` is `S` up to the maps of the guide.** `exts` are the channels of the environment. -/
def FState.alike (ps : List TParam) (exts : List Name) (g : Guide) (S S' : FState) : Bool :=
  exts.all (fun n => decide (g.d.ν.f n = n)) &&
  storeAlike g.d.ν (FutVal.ren g.d.ν) S.Φ S'.Φ && storeAlike g.d.ν (MBox.ren g.d.ν) S.M S'.M &&
  storeAlike g.d.γ (GEntry.ren g.d.γ g.d.ν) S.G S'.G &&
  (S.T.map Prod.fst).all (fun i =>
    match S.T.lookup i, S'.T.lookup (g.d.π.f i), g.task.lookup i with
    | some t, some t', some (ρ, β, πs) => t.alike ps g.d.ν ρ β πs t' && decide (S'.grp.lookup (g.d.π.f i) = (S.grp.lookup i).map g.d.γ.f)
    | _, _, _ => false) &&
  (S'.T.map Prod.fst).all (fun j => (S.T.lookup (g.d.π.g j)).isSome)

section AlikeSound

variable {ps : List TParam}

theorem Stack.alike_sound {ν : Ren} : ∀ {πs : List Ren} {Ξ Ξ' : Stack}, Stack.alike ps ν πs Ξ Ξ' = true →
    (∀ b, b ∈ Ξ → refsOn ps b.2.refs) → (∀ b, b ∈ Ξ' → refsOn ps b.2.refs) → Stack.Same ν Ξ Ξ'
  | _, [], [], _, _, _ => trivial
  | [], [], _ :: _, h, _, _ | _ :: _, [], _ :: _, h, _, _ | [], _ :: _, [], h, _, _ | _ :: _, _ :: _, [], h, _, _
  | [], _ :: _, _ :: _, h, _, _ => by simp [Stack.alike] at h
  | π :: πs, b :: Ξ, b' :: Ξ', h, h₁, h₂ => by
    simp only [Stack.alike, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨⟨π, Prod.ext h.1.1 (Goal.eqv_sound h.1.2 (h₂ b' List.mem_cons_self) ?_)⟩,
      Stack.alike_sound h.2 (fun b hb => h₁ b (List.mem_cons_of_mem _ hb)) (fun b hb => h₂ b (List.mem_cons_of_mem _ hb))⟩
    show refsOn ps (b.2.ren π ν).refs
    rw [Goal.refs_ren]; exact h₁ b List.mem_cons_self

theorem Task.alike_sound {ν ρ β : Ren} {πs : List Ren} {t t' : Task} (h : t.alike ps ν ρ β πs t' = true) (h₁ : t.InstOn ps)
    (h₂ : t'.InstOn ps) : t.Same ν t' := by
  simp only [Task.alike, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hn, hp⟩, hs⟩ := h
  refine ⟨ρ, β, hn, Proc.eqv_sound hp h₂.1 (by rw [Proc.refs_ren]; exact h₁.1), ?_⟩
  obtain ⟨Q, s⟩ := t
  obtain ⟨Q', s'⟩ := t'
  cases s <;> cases s' <;> first | (simp only [Status.alike, Bool.false_eq_true] at hs; done) | skip
  · trivial
  · simp only [Status.alike, Bool.and_eq_true, decide_eq_true_eq] at hs
    exact ⟨Stack.alike_sound hs.1 (h₁.2 _ _ rfl) (h₂.2 _ _ rfl), hs.2⟩
  all_goals (simp only [Status.alike, decide_eq_true_eq] at hs; exact hs)

theorem storeAlike_sound {α : Type} [DecidableEq α] {ν : Ren} {r : α → α} {l l' : List (Nat × α)} (h : storeAlike ν r l l' = true)
    (n : Nat) : l'.lookup (ν.f n) = (l.lookup n).map r := by
  simp only [storeAlike, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  cases e : l.lookup n with
  | some a => rw [← e]; exact h.1 n (key_of_lookup e)
  | none =>
    cases e' : l'.lookup (ν.f n) with
    | none => rfl
    | some b =>
      have := h.2 _ (key_of_lookup e')
      rw [ν.gf, e] at this; cases this

/-- **What `alike` says is so.** -/
theorem FState.alike_sound {D : Decls} {exts : List Name} (hext : ∀ n, D.ext n ≠ none → n ∈ exts) {g : Guide} {S S' : FState}
    (h : S.alike ps exts g S' = true) (h₁ : S.den.InstOn ps) (h₂ : S'.den.InstOn ps) : Iso D g.d S.den S'.den := by
  unfold FState.alike at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, e⟩, f⟩, k⟩ := h
  have task : ∀ i t, S.T.lookup i = some t → ∃ t', S'.T.lookup (g.d.π.f i) = some t' ∧ t.Same g.d.ν t' ∧
      S'.grp.lookup (g.d.π.f i) = (S.grp.lookup i).map g.d.γ.f := by
    intro i t hi
    have := f i (key_of_lookup hi)
    rw [hi] at this
    split at this
    · rename_i t₁ t' ρ β πs e₁ hi' _
      cases e₁
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact ⟨t', hi', Task.alike_sound this.1 (h₁ i t hi) (h₂ _ t' hi'), this.2⟩
    · cases this
  refine ⟨fun n hn => a n (hext n hn), storeAlike_sound b, storeAlike_sound c, fun i => ?_, storeAlike_sound e, fun i hi => ?_⟩
  · show Option.Rel _ (S.T.lookup i) (S'.T.lookup (g.d.π.f i))
    cases hi : S.T.lookup i with
    | some t => obtain ⟨t', hi', hs, _⟩ := task i t hi; rw [hi']; exact .some hs
    | none =>
      cases hi' : S'.T.lookup (g.d.π.f i) with
      | none => exact .none
      | some t' =>
        have := k _ (key_of_lookup hi')
        rw [g.d.π.gf, hi] at this; cases this
  · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hi
    obtain ⟨_, _, _, hg⟩ := task i t ht
    exact hg

end AlikeSound

end StreamLog
