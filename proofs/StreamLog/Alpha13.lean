/-
StreamLog v0.13.12, §1.7 and §4.3: **processes up to the names of their `ν`-binders**.

The specification reads processes up to α-conversion. The mechanization does not: R-NEWC and
R-NEWF take the name of the binder itself, so progress asks that the binders of distinct tasks
are distinct (`State13.BindersApart`), a condition on the representative and not on the state.
This file shows that it is no condition on the state:

* `State13.Alpha S S'`: `S'` is `S` with the bound names of each task renamed, by a bijection
  of the names that leaves the free names of the task alone. Nothing else differs, and the two
  have the same free names (`Proc.fn_ren_fix`), hence the same reachable names, closed and
  abandoned channels, and members of groups.
* `exists_apart13`: every well-typed state has such a representative with the binders of
  distinct tasks apart, and it is well-typed under the same `Δ` with the same owners.
-/
import StreamLog.ProcVariants
import StreamLog.Names13

namespace StreamLog

/-! ### Names of a renamed term, action and process -/

mutual
theorem Term.names_ren (ρ ν : Ren) : ∀ t : Term, (t.ren ρ ν).names = t.names.map ν.f
  | .var _ => rfl
  | .const _ => rfl
  | .con _ args => Term.namesL_renL ρ ν args
  | .name _ => rfl
  | .setv vs => Term.namesL_renL ρ ν vs
theorem Term.namesL_renL (ρ ν : Ren) : ∀ ts : List Term,
    Term.namesL (Term.renL ρ ν ts) = (Term.namesL ts).map ν.f
  | [] => rfl
  | t :: ts => by
    simp only [Term.renL, Term.namesL, List.map_append, Term.names_ren ρ ν t,
      Term.namesL_renL ρ ν ts]
end

theorem Term.namesL_map_ren (ρ ν : Ren) (ts : List Term) :
    Term.namesL (ts.map (Term.ren ρ ν)) = (Term.namesL ts).map ν.f := by
  rw [← Term.renL_eq_map]; exact Term.namesL_renL ρ ν ts

mutual
/-- A renaming of names that leaves the names of a term alone leaves the term alone. -/
theorem Term.ren_names_fixed (ν : Ren) : ∀ t : Term, (∀ n, n ∈ t.names → ν.f n = n) →
    t.ren Ren.id ν = t
  | .var _, _ => rfl
  | .const _, _ => rfl
  | .con _ args, h => by simp only [Term.ren]; rw [Term.renL_names_fixed ν args h]
  | .name n, h => by
    show Term.name (ν.f n) = .name n
    rw [h n (List.mem_cons.mpr (Or.inl rfl))]
  | .setv vs, h => by simp only [Term.ren]; rw [Term.renL_names_fixed ν vs h]
theorem Term.renL_names_fixed (ν : Ren) : ∀ ts : List Term,
    (∀ n, n ∈ Term.namesL ts → ν.f n = n) → Term.renL Ren.id ν ts = ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Term.renL]
    rw [Term.ren_names_fixed ν t (fun n hn => h n (List.mem_append.mpr (Or.inl hn))),
      Term.renL_names_fixed ν ts (fun n hn => h n (List.mem_append.mpr (Or.inr hn)))]
end

theorem Term.map_ren_names_fixed (ν : Ren) {ts : List Term}
    (h : ∀ n, n ∈ Term.namesL ts → ν.f n = n) : ts.map (Term.ren Ren.id ν) = ts := by
  rw [← Term.renL_eq_map]; exact Term.renL_names_fixed ν ts h

theorem Cap.names_ren (ρ ν : Ren) : ∀ w : Cap, (w.ren ρ ν).names = w.names.map ν.f
  | .fut _ => rfl
  | .pvar _ => rfl

theorem Cap.namesL_ren (ρ ν : Ren) : ∀ ws : List Cap,
    Cap.namesL (ws.map (Cap.ren ρ ν)) = (Cap.namesL ws).map ν.f
  | [] => rfl
  | w :: ws => by
    simp only [List.map_cons, Cap.namesL, List.map_append, Cap.names_ren, Cap.namesL_ren ρ ν ws]

theorem Actual.namesL_ren (ρ ν : Ren) : ∀ es : List Actual,
    Actual.namesL (es.map (Actual.ren ρ ν)) = (Actual.namesL es).map ν.f
  | [] => rfl
  | .tm t :: es => by
    simp only [List.map_cons, Actual.ren, Actual.namesL, Actual.names, List.map_append,
      Term.names_ren, Actual.namesL_ren ρ ν es]
  | .cap w :: es => by
    simp only [List.map_cons, Actual.ren, Actual.namesL, Actual.names, List.map_append,
      Cap.names_ren, Actual.namesL_ren ρ ν es]

theorem Action.names_ren (ρ ν : Ren) (a : Action) : (a.ren ρ ν).names = a.names.map ν.f := by
  cases a <;>
    simp only [Action.ren, Action.names, Term.names_ren, Term.namesL_map_ren, Actual.namesL_ren,
      Cap.names_ren, Cap.namesL_ren, List.map_append]

theorem Ren.f_eq_iff {ν : Ren} {a b : Nat} : ν.f a = ν.f b ↔ a = b :=
  ⟨fun e => ν.f_inj e, fun e => by rw [e]⟩

theorem List.filter_map_ren (ν : Ren) (p q : Name → Bool) (h : ∀ n, q (ν.f n) = p n) :
    ∀ l : List Name, (l.map ν.f).filter q = (l.filter p).map ν.f
  | [] => rfl
  | n :: l => by
    simp only [List.map_cons, List.filter_cons, h n]
    split
    · simp only [List.map_cons, List.filter_map_ren ν p q h l]
    · exact List.filter_map_ren ν p q h l

/-- The free names of a renamed process are the renamed free names. -/
theorem Proc.fn_ren (ρ ν : Ren) : ∀ P : Proc, (P.ren ρ ν).fn = P.fn.map ν.f
  | .nil => rfl
  | .act a P => by simp only [Proc.ren, Proc.fn, a.names_ren, Proc.fn_ren ρ ν P, List.map_append]
  | .ite _ ū P Q => by
    simp only [Proc.ren, Proc.fn, Term.namesL_map_ren, Proc.fn_ren ρ ν P, Proc.fn_ren ρ ν Q,
      List.map_append]
  | .par P Q => by simp only [Proc.ren, Proc.fn, Proc.fn_ren ρ ν P, Proc.fn_ren ρ ν Q, List.map_append]
  | .newc c _ _ P => by
    simp only [Proc.ren, Proc.fn, Proc.fn_ren ρ ν P]
    exact List.filter_map_ren ν _ _ (fun n => by simp [Ren.f_eq_iff]) _
  | .newf φ _ P => by
    simp only [Proc.ren, Proc.fn, Proc.fn_ren ρ ν P]
    exact List.filter_map_ren ν _ _ (fun n => by simp [Ren.f_eq_iff]) _
  | .ex _ _ P => Proc.fn_ren ρ ν P
  | .recvc k _ _ P => by
    simp only [Proc.ren, Proc.fn, Term.names_ren, Proc.fn_ren ρ ν P, List.map_append]
  | .on k _ _ P Q => by
    simp only [Proc.ren, Proc.fn, Term.names_ren, Proc.fn_ren ρ ν P, Proc.fn_ren ρ ν Q,
      List.map_append]
  | .newce c cp cm _ _ P => by
    simp only [Proc.ren, Proc.fn, Proc.fn_ren ρ ν P]
    exact List.filter_map_ren ν _ _ (fun n => by simp [Ren.f_eq_iff]) _

theorem Proc.fn_ren_fix {P : Proc} {ν : Ren} (h : ∀ n, n ∈ P.fn → ν.f n = n) :
    (P.ren Ren.id ν).fn = P.fn := by
  rw [Proc.fn_ren]
  exact (List.map_congr_left (g := id) h).trans (List.map_id _)

/-! ### Representatives of a state -/

/-- `S` with the names of each task renamed, binders included. -/
def State13.renTasks (S : State13) (f : Ident → Ren) : State13 :=
  { S with T := fun i => (S.T i).map fun t => ⟨t.proc.ren Ren.id (f i), t.st⟩ }

/-- `S'` is `S` up to the names of `ν`-binders: each task is renamed by a bijection of the
names that leaves its free names alone. -/
def State13.Alpha (S S' : State13) : Prop :=
  ∃ f : Ident → Ren, (∀ i t, S.T i = some t → ∀ n, n ∈ t.proc.fn → (f i).f n = n) ∧
    S' = S.renTasks f

section RenTasks

variable {S : State13} {f : Ident → Ren}

theorem State13.renTasks_some {i : Ident} {t' : Task} (h : (S.renTasks f).T i = some t') :
    ∃ t, S.T i = some t ∧ t' = ⟨t.proc.ren Ren.id (f i), t.st⟩ := by
  have h' : (S.T i).map (fun t => (⟨t.proc.ren Ren.id (f i), t.st⟩ : Task)) = some t' := h
  obtain ⟨t, ht, e⟩ := Option.map_eq_some_iff.mp h'
  exact ⟨t, ht, e.symm⟩

theorem State13.renTasks_of {i : Ident} {t : Task} (h : S.T i = some t) :
    (S.renTasks f).T i = some ⟨t.proc.ren Ren.id (f i), t.st⟩ := by
  show (S.T i).map _ = _; rw [h]; rfl

theorem State13.renTasks_none {i : Ident} : (S.renTasks f).T i = none ↔ S.T i = none :=
  Option.map_eq_none_iff

variable (hf : ∀ i t, S.T i = some t → ∀ n, n ∈ t.proc.fn → (f i).f n = n)
include hf

theorem reach_renTasks {n : Name} : Reach (S.renTasks f) n ↔ Reach S n := by
  constructor
  · intro h
    induction h with
    | proc hi hn =>
      obtain ⟨t, ht, rfl⟩ := State13.renTasks_some hi
      rw [Proc.fn_ren_fix (hf _ _ ht)] at hn
      exact .proc ht hn
    | fut _ hφ hn ih => exact .fut ih hφ hn
    | msgC _ hc hm hn ih => exact .msgC ih hc hm hn
    | msgM _ hc he hm hn ih => exact .msgM ih hc he hm hn
  · intro h
    induction h with
    | proc hi hn => exact .proc (State13.renTasks_of hi) (by rw [Proc.fn_ren_fix (hf _ _ hi)]; exact hn)
    | fut _ hφ hn ih => exact .fut ih hφ hn
    | msgC _ hc hm hn ih => exact .msgC ih hc hm hn
    | msgM _ hc he hm hn ih => exact .msgM ih hc he hm hn

theorem abandoned_renTasks {c : Name} : Abandoned (S.renTasks f) c ↔ Abandoned S c := by
  unfold Abandoned
  simp only [reach_renTasks hf]
  exact Iff.rfl

omit hf in
theorem anc_renTasks {g h : GName} : Anc (S.renTasks f) g h ↔ Anc S g h := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | up hG hp _ ih => exact .up hG hp ih
  · intro h
    induction h with
    | refl => exact .refl _
    | up hG hp _ ih => exact .up hG hp ih

omit hf in
theorem hasMember_renTasks {h : GName} : HasMember (S.renTasks f) h ↔ HasMember S h := by
  constructor
  · rintro ⟨i, t, g, hi, hg, ha⟩
    obtain ⟨t₀, ht₀, _⟩ := State13.renTasks_some hi
    exact ⟨i, t₀, g, ht₀, hg, anc_renTasks.mp ha⟩
  · rintro ⟨i, t, g, hi, hg, ha⟩
    exact ⟨i, _, g, State13.renTasks_of hi, hg, anc_renTasks.mpr ha⟩

end RenTasks

/-! ### Typing of a representative -/

theorem Action.TClosed.ren {a : Action} (h : a.TClosed) (ρ ν : Ren) : (a.ren ρ ν).TClosed := by
  cases a <;> exact h

theorem Proc.TClosed.ren : ∀ {P : Proc}, P.TClosed → ∀ ρ ν : Ren, (P.ren ρ ν).TClosed
  | .nil, _, _, _ => trivial
  | .act _ P, h, ρ, ν => ⟨h.1.ren ρ ν, Proc.TClosed.ren (P := P) h.2 ρ ν⟩
  | .ite _ _ P Q, h, ρ, ν =>
    ⟨h.1, Proc.TClosed.ren (P := P) h.2.1 ρ ν, Proc.TClosed.ren (P := Q) h.2.2 ρ ν⟩
  | .par P Q, h, ρ, ν =>
    ⟨Proc.TClosed.ren (P := P) h.1 ρ ν, Proc.TClosed.ren (P := Q) h.2 ρ ν⟩
  | .newc _ _ _ P, h, ρ, ν => ⟨h.1, Proc.TClosed.ren (P := P) h.2 ρ ν⟩
  | .newf _ _ P, h, ρ, ν => ⟨h.1, Proc.TClosed.ren (P := P) h.2 ρ ν⟩
  | .ex _ _ P, h, ρ, ν => ⟨h.1, Proc.TClosed.ren (P := P) h.2 ρ ν⟩
  | .recvc _ _ _ P, h, ρ, ν => Proc.TClosed.ren (P := P) h ρ ν
  | .on _ _ _ P Q, h, ρ, ν =>
    ⟨Proc.TClosed.ren (P := P) h.1 ρ ν, Proc.TClosed.ren (P := Q) h.2 ρ ν⟩
  | .newce _ _ _ _ _ P, h, ρ, ν => ⟨h.1, Proc.TClosed.ren (P := P) h.2 ρ ν⟩

/-- A renaming of the names outside `dom Δ` keeps the typing of a process. -/
theorem Typed.ren_fix {D : Decls} {Γ : Ctx} {Δ : NCtx} {Pi : PCtx} {P : Proc} {ν : Ren}
    (h : Typed D VSet.empty Γ Δ Pi P) (hν : ∀ n, Δ n ≠ none → ν.f n = n)
    (hpi : ∀ φ, Pi (.fut φ) ≠ none → Δ φ ≠ none) :
    Typed D VSet.empty Γ Δ Pi (P.ren Ren.id ν) := by
  have h' := h.ren Ren.id ν
  rw [NCtx.ren_of_fix hν] at h'
  have e : Pi.ren Ren.id ν = Pi := by
    funext w
    cases w with
    | pvar y => rfl
    | fut φ =>
      have e₁ := congrFun (NCtx.ren_of_fix (Δ := fun n => (Pi (.fut n))) (ν := ν)
        (fun n hn => hν n (hpi n hn))) φ
      exact e₁
  rw [e] at h'
  exact h'

section Fix

variable {ν : Ren}

theorem Proc.sendView_ren {Q Q' : Proc} {k t : Term} {ws : List Cap}
    (h : Q.sendView = some (k, t, ws, Q')) :
    (Q.ren Ren.id ν).sendView =
      some (k.ren Ren.id ν, t.ren Ren.id ν, ws.map (Cap.ren Ren.id ν), Q'.ren Ren.id ν) := by
  unfold Proc.sendView at h
  split at h
  · cases h; rfl
  · cases h; rfl
  · cases h

theorem Proc.recvView_ren {Q Q' : Proc} {k : Term} {x : Var} {ys : List Var}
    (h : Q.recvView = some (k, x, ys, Q')) :
    (Q.ren Ren.id ν).recvView = some (k.ren Ren.id ν, x, ys, Q'.ren Ren.id ν) := by
  unfold Proc.recvView at h
  split at h
  · cases h; rfl
  · cases h
    simp only [Proc.ren, Proc.recvView, Ren.id, List.map_id']
  · cases h

theorem Proc.sendView_fn {Q Q' : Proc} {k t : Term} {ws : List Cap}
    (h : Q.sendView = some (k, t, ws, Q')) : ∀ n, n ∈ k.names → n ∈ Q.fn := by
  unfold Proc.sendView at h
  split at h
  · cases h; intro n hn; simp [Proc.fn, Action.names, hn]
  · cases h; intro n hn; simp [Proc.fn, Action.names, hn]
  · cases h

theorem Proc.recvView_fn {Q Q' : Proc} {k : Term} {x : Var} {ys : List Var}
    (h : Q.recvView = some (k, x, ys, Q')) : ∀ n, n ∈ k.names → n ∈ Q.fn := by
  unfold Proc.recvView at h
  split at h
  · cases h; intro n hn; simp [Proc.fn, Action.names, hn]
  · cases h; intro n hn; simp [Proc.fn, hn]
  · cases h

/-- The query, the template and the binders of a query form are not touched. -/
theorem QForm.ren_fix {Q : Proc} {p : PredSym} {ū : List Term} {ot : Option Term}
    (h : QForm Q p ū ot) (hν : ∀ n, n ∈ Q.fn → ν.f n = n) : QForm (Q.ren Ren.id ν) p ū ot := by
  cases h with
  | @once _ _ Q =>
    have e : ū.map (Term.ren Ren.id ν) = ū := Term.map_ren_names_fixed ν
      (fun n hn => hν n (by simp [Proc.fn, Action.names, hn]))
    simp only [Proc.ren, Action.ren, e]; exact .once
  | ite =>
    have e : ū.map (Term.ren Ren.id ν) = ū := Term.map_ren_names_fixed ν
      (fun n hn => hν n (by simp [Proc.fn, hn]))
    simp only [Proc.ren, e]; exact .ite
  | @all d t _ _ Q =>
    have e : ū.map (Term.ren Ren.id ν) = ū := Term.map_ren_names_fixed ν
      (fun n hn => hν n (by simp [Proc.fn, Action.names, hn]))
    have e' : t.ren Ren.id ν = t := Term.ren_names_fixed ν t
      (fun n hn => hν n (by simp [Proc.fn, Action.names, hn]))
    simp only [Proc.ren, Action.ren, e, e']; exact .all

theorem name_ren_fix {n : Name} (h : ν.f n = n) : (Term.name n).ren Ren.id ν = .name n := by
  show Term.name (ν.f n) = _; rw [h]

/-- The status of a task coheres with the head of its renamed process, too. -/
theorem StatusCoh13.ren_fix {S : State13} {f : Ident → Ren} {Q : Proc} {st : Status}
    (h : StatusCoh13 S Q st) (hν : ∀ n, n ∈ Q.fn → ν.f n = n) :
    StatusCoh13 (S.renTasks f) (Q.ren Ren.id ν) st := by
  cases st with
  | run => trivial
  | srch Ξ A =>
    obtain ⟨p, ū, ot, hq⟩ := h
    exact ⟨p, ū, ot, hq.ren_fix hν⟩
  | waitf φ =>
    obtain ⟨x, Q', rfl⟩ := h
    refine ⟨x, Q'.ren Ren.id ν, ?_⟩
    simp only [Proc.ren, Action.ren]
    rw [name_ren_fix (hν φ (by simp [Proc.fn, Action.names, Term.names]))]
    rfl
  | waitc c =>
    obtain ⟨mb, hc, h⟩ := h
    refine ⟨mb, hc, ?_⟩
    rcases h with ⟨k, x, ys, Q', hv, hb⟩ | ⟨k, x, ys, Q₁, Q₂, rfl, hb⟩
    · refine Or.inl ⟨k, x, ys, Q'.ren Ren.id ν, ?_, hb⟩
      rw [Proc.recvView_ren hv, name_ren_fix (hν k (Proc.recvView_fn hv k (by simp [Term.names])))]
    · refine Or.inr ⟨k, x, ys, Q₁.ren Ren.id ν, Q₂.ren Ren.id ν, ?_, hb⟩
      simp only [Proc.ren]
      rw [name_ren_fix (hν k (by simp [Proc.fn, Term.names]))]
      simp [Ren.id]
  | blk c =>
    obtain ⟨mb, hc, k, t, ws, Q', hv, hb⟩ := h
    refine ⟨mb, hc, k, t.ren Ren.id ν, ws.map (Cap.ren Ren.id ν), Q'.ren Ren.id ν, ?_, hb⟩
    rw [Proc.sendView_ren hv, name_ren_fix (hν k (Proc.sendView_fn hv k (by simp [Term.names])))]

end Fix

section Rep

variable {P : Program} {Δ : NCtx} {S : State13} {Pis : Ident → PCtx} {f : Ident → Ren}

theorem WTW13U.fn_dom (h : WTW13U P Δ S Pis) {i : Ident} {t : Task} (hi : S.T i = some t) :
    ∀ n, n ∈ t.proc.fn → Δ n ≠ none := by
  obtain ⟨⟨Γ, _, hty⟩, _, _⟩ := h.tasks i t hi
  refine hty.fn_dom (fun φ hφ => ?_)
  cases hτ : Pis i (.fut φ) with
  | none => exact absurd hτ hφ
  | some τ => rw [(h.taskOwn i φ τ hτ).2]; exact Option.some_ne_none _

/-- A representative by renamings that leave `dom Δ` alone is one in the sense of `Alpha`. -/
theorem WTW13U.alpha (h : WTW13U P Δ S Pis) (hf : ∀ i n, Δ n ≠ none → (f i).f n = n) :
    S.Alpha (S.renTasks f) :=
  ⟨f, fun i _ hi n hn => hf i n (h.fn_dom hi n hn), rfl⟩

/-- **A representative of a well-typed state is well-typed**, under the same `Δ` and with the
same owners. -/
theorem WTW13.renTasks (h : WTW13 P Δ S Pis) (hf : ∀ i n, Δ n ≠ none → (f i).f n = n) :
    WTW13 P Δ (S.renTasks f) Pis where
  finΦ := h.finΦ
  finM := h.finM
  finT := h.finT.imp fun _ hl i hi => hl i (fun e => hi (State13.renTasks_none.mpr e))
  finG := h.finG
  dom := h.dom
  disj := h.disj
  agree := h.agree
  store := h.store
  mbox := h.mbox
  grpTop := fun k ge hk => by
    have := h.grpTop k ge hk
    clear hk
    induction this with
    | top hG hp => exact .top hG hp
    | up hG hp _ ih => exact .up hG hp ih
  grpCap := h.grpCap
  grpOfTask := fun i _ g hi hg => by
    obtain ⟨t, ht, _⟩ := State13.renTasks_some hi
    exact h.grpOfTask i t g ht hg
  grpMarked := fun k g ge ge' ha hG hm hG' =>
    h.grpMarked k g ge ge' (anc_renTasks.mp ha) hG hm hG'
  tasks := fun i t' hi => by
    obtain ⟨t, ht, rfl⟩ := State13.renTasks_some hi
    obtain ⟨⟨Γ, hU, hty⟩, hcoh, hinv⟩ := h.tasks i t ht
    have hfn : ∀ n, n ∈ t.proc.fn → (f i).f n = n := fun n hn => hf i n (h.toWTW13U.fn_dom ht n hn)
    refine ⟨⟨Γ, hU, hty.ren_fix (hf i) (fun φ hφ => ?_)⟩, hcoh.ren_fix hfn, fun Ξ A e => ?_⟩
    · cases hτ : Pis i (.fut φ) with
      | none => exact absurd hτ hφ
      | some τ => rw [(h.taskOwn i φ τ hτ).2]; exact Option.some_ne_none _
    · obtain ⟨p, ū, ot, Y, hq, htrav, hA⟩ := hinv Ξ A e
      exact ⟨p, ū, ot, Y, hq.ren_fix hfn, htrav, hA⟩
  empty := fun i hi => h.empty i (State13.renTasks_none.mp hi)
  pvar := h.pvar
  taskOwn := h.taskOwn
  msgOwn := h.msgOwn
  grpOwn := h.grpOwn
  owned := h.owned
  tt := h.tt
  tm := h.tm
  tg := h.tg
  mg := h.mg
  mm := h.mm
  gg := h.gg
  grpMember := fun k ge hk => hasMember_renTasks.mpr (h.grpMember k ge hk)
  drained := fun c mb hc ha => h.drained c mb hc ((abandoned_renTasks
    (fun i _ hi n hn => hf i n (h.toWTW13U.fn_dom hi n hn))).mp ha)

/-- Renamings that leave a finite set alone and move the binders of finitely many tasks
apart. -/
theorem exists_apart_list (T : Tasks) (L : List Name)
    (hd : ∀ i t, T i = some t → ∀ c, c ∈ t.proc.bn → c ∉ L) : ∀ l : List Ident,
    ∃ f : Ident → Ren, (∀ i n, n ∈ L → (f i).f n = n) ∧
      ∀ i j ti tj, i ∈ l → j ∈ l → i ≠ j → T i = some ti → T j = some tj →
        ∀ c, c ∈ ti.proc.bn.map (f i).f → c ∉ tj.proc.bn.map (f j).f
  | [] => ⟨fun _ => Ren.id, fun _ _ _ => rfl, fun _ _ _ _ h => by cases h⟩
  | k :: l => by
    obtain ⟨f, hfix, hap⟩ := exists_apart_list T L hd l
    let bnOf : Ident → List Name := fun j => ((T j).map fun t => t.proc.bn.map (f j).f).getD []
    have hbn : ∀ {j tj}, T j = some tj → bnOf j = tj.proc.bn.map (f j).f := by
      intro j tj hj; simp only [bnOf, hj]; rfl
    obtain ⟨ν, hν, hνL⟩ := Ren.apart_fix L (((T k).map fun t => t.proc.bn).getD []) (l.flatMap bnOf)
      (fun c hc => by
        cases hk : T k with
        | none => rw [hk] at hc; cases hc
        | some t => rw [hk] at hc; exact hd k t hk c hc)
    refine ⟨fun i => if i = k then ν else f i, fun i n hn => ?_, ?_⟩
    · dsimp only
      split
      · exact hνL n hn
      · exact hfix i n hn
    · -- the binders of `k` avoid those of every other task of `l`
      have key : ∀ j tk tj, j ∈ l → T k = some tk → T j = some tj →
          ∀ c, c ∈ tk.proc.bn.map ν.f → c ∉ tj.proc.bn.map (f j).f := by
        intro j tk tj hj hk hj' c hc hc'
        obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
        exact hν c₀ (by rw [hk]; exact hc₀) (List.mem_flatMap.mpr ⟨j, hj, by rw [hbn hj']; exact hc'⟩)
      intro i j ti tj hi hj hij hTi hTj c hc hc'
      by_cases hik : i = k
      · subst hik
        have hji : j ≠ i := fun e => hij e.symm
        simp only [ite_true] at hc
        simp only [hji, ite_false] at hc'
        exact key j ti tj ((List.mem_cons.mp hj).resolve_left hji) hTi hTj c hc hc'
      · simp only [hik, ite_false] at hc
        by_cases hjk : j = k
        · subst hjk
          simp only [ite_true] at hc'
          exact key i tj ti ((List.mem_cons.mp hi).resolve_left hik) hTj hTi c hc' hc
        · simp only [hjk, ite_false] at hc'
          exact hap i j ti tj ((List.mem_cons.mp hi).resolve_left hik)
            ((List.mem_cons.mp hj).resolve_left hjk) hij hTi hTj c hc hc'

/-- **Every well-typed state has a representative with binders apart**: a renaming of the bound
names of its tasks, well-typed under the same `Δ` with the same owners, in which the
`ν`-binders of distinct tasks are distinct. -/
theorem exists_apart13 (hP : P.Ok) (h : WTW13 P Δ S Pis) :
    ∃ f : Ident → Ren, S.Alpha (S.renTasks f) ∧ WTW13 P Δ (S.renTasks f) Pis ∧
      (S.renTasks f).BindersApart := by
  classical
  -- `dom Δ` is finite
  obtain ⟨L₀, hL₀⟩ := h.toWTW13U.unalloc_of_fresh hP
  have hdom : ∀ n, Δ n ≠ none → n ∈ L₀ := by
    intro n hn
    apply Classical.byContradiction
    intro hnl
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hL₀ n hnl
    rcases (h.dom n).mp hn with e | e | e | e
    · exact e h₁
    · exact e h₂
    · exact h₃ e
    · exact e h₄
  obtain ⟨l, hl⟩ := h.finT
  obtain ⟨f, hfix, hap⟩ := exists_apart_list S.T (L₀.filter fun n => Δ n ≠ none)
    (fun i t hi c hc hcL => by
      obtain ⟨⟨Γ, _, hty⟩, _, _⟩ := h.tasks i t hi
      have := (List.mem_filter.mp hcL).2
      simp only [ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not] at this
      exact this (hty.bn_fresh c hc)) l
  have hf : ∀ i n, Δ n ≠ none → (f i).f n = n := fun i n hn =>
    hfix i n (List.mem_filter.mpr ⟨hdom n hn, by simpa using hn⟩)
  refine ⟨f, h.toWTW13U.alpha hf, h.renTasks hf, ?_⟩
  intro i j ti tj hij hi hj c hc
  obtain ⟨ti, hi', rfl⟩ := State13.renTasks_some hi
  obtain ⟨tj, hj', rfl⟩ := State13.renTasks_some hj
  simp only [Proc.bn_ren] at hc ⊢
  exact hap i j ti tj (hl i (by rw [hi']; exact Option.some_ne_none _))
    (hl j (by rw [hj']; exact Option.some_ne_none _)) hij hi' hj' c hc

end Rep

end StreamLog
