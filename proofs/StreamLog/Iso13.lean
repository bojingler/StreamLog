/-
StreamLog v0.13.14, §3.1: **states up to the names of everything that has been made**.

Two runs that differ only in the order of independent steps give the tasks, groups, channels and futures that they make other numbers, and
the clauses that they take other variables. `Iso S S'` says that two states differ in nothing else: there are bijections of the identities of
tasks (`π`), of groups (`γ`) and of names (`ν`), and for each task there is one of its variables and one of its names, binders included,
which is `ν` on the names that are free in it (`Task.Same`).

What the rules read of a state carries over: which names are reachable, which channels are closed or abandoned, which groups have members,
which tasks are doomed; and settling (`Iso.settle`). `Iso` is an equivalence.
-/
import StreamLog.Alpha13
import StreamLog.Run

namespace StreamLog

/-! ### The parts of a state, renamed -/

def FutVal.ren (ν : Ren) : FutVal → FutVal
  | .unbound => .unbound
  | .val v => .val (v.ren Ren.id ν)
  | .err e => .err e

def Msg.ren (ν : Ren) (m : Msg) : Msg := ⟨m.v.ren Ren.id ν, m.caps.map ν.f⟩

def MBox.ren (ν : Ren) (mb : MBox) : MBox :=
  ⟨mb.q.map (Msg.ren ν), mb.κ, mb.mark, mb.ends.map (fun e => (ν.f e.1, ν.f e.2))⟩

def GEntry.ren (γ ν : Ren) (ge : GEntry) : GEntry := ⟨ge.parent.map γ.f, ν.f ge.cap, ge.mark⟩

/-- A branch of a search renamed. -/
def Branch.rename (π ν : Ren) (b : Branch) : Branch := (b.1.map (Term.ren π ν), b.2.ren π ν)

/-- Two stacks are the same up to the names `ν` and the variables of each branch: a branch has its own (§3.4). -/
def Stack.Same (ν : Ren) : Stack → Stack → Prop
  | [], [] => True
  | b :: Ξ, b' :: Ξ' => (∃ π : Ren, b' = b.rename π ν) ∧ Stack.Same ν Ξ Ξ'
  | _, _ => False

/-- Two statuses are the same up to `ρ` and `ν`. -/
def Status.Same (ρ ν : Ren) : Status → Status → Prop
  | .run, .run => True
  | .srch Ξ A, .srch Ξ' A' => Stack.Same ν Ξ Ξ' ∧ A' = A.map (Term.ren ρ ν)
  | .waitf φ, .waitf φ' => φ' = ν.f φ
  | .waitc c, .waitc c' => c' = ν.f c
  | .blk c, .blk c' => c' = ν.f c
  | _, _ => False

/-- Two tasks are the same: the process up to its variables (`ρ`) and its names (`β`), binders included, where `β` is `ν` on the free ones;
the status up to `ρ` and `ν`. -/
def Task.Same (ν : Ren) (t t' : Task) : Prop :=
  ∃ ρ β : Ren, (∀ n, n ∈ t.proc.fn → β.f n = ν.f n) ∧ t'.proc = t.proc.ren ρ β ∧ t.st.Same ρ ν t'.st

/-- The bijections between two states. -/
structure Maps where
  π : Ren
  γ : Ren
  ν : Ren

/-- **`S'` is `S` up to `d`.** -/
structure Iso (D : Decls) (d : Maps) (S S' : State13) : Prop where
  ext : ∀ n, D.ext n ≠ none → d.ν.f n = n
  Φ : ∀ φ, S'.Φ (d.ν.f φ) = (S.Φ φ).map (FutVal.ren d.ν)
  M : ∀ c, S'.M (d.ν.f c) = (S.M c).map (MBox.ren d.ν)
  T : ∀ i, Option.Rel (Task.Same d.ν) (S.T i) (S'.T (d.π.f i))
  G : ∀ g, S'.G (d.γ.f g) = (S.G g).map (GEntry.ren d.γ d.ν)
  /-- of tasks that are there: one that has ended may point to a group that has ended, too -/
  grp : ∀ i, S.T i ≠ none → S'.grp (d.π.f i) = (S.grp i).map d.γ.f

/-! ### There and back, and one after the other -/

theorem Ren.ext' {ρ σ : Ren} (hf : ρ.f = σ.f) (hg : ρ.g = σ.g) : ρ = σ := by
  cases ρ; cases σ; cases hf; cases hg; rfl

theorem Ren.comp_inv (ρ : Ren) : ρ.comp ρ.inv = Ren.id := Ren.ext' (funext ρ.gf) (funext ρ.gf)

theorem Cap.ren_ren (ρ ν ρ' ν' : Ren) (w : Cap) : (w.ren ρ ν).ren ρ' ν' = w.ren (ρ.comp ρ') (ν.comp ν') := by cases w <;> rfl

theorem Cap.ren_id (w : Cap) : w.ren Ren.id Ren.id = w := by cases w <;> rfl

theorem Actual.ren_ren (ρ ν ρ' ν' : Ren) (e : Actual) : (e.ren ρ ν).ren ρ' ν' = e.ren (ρ.comp ρ') (ν.comp ν') := by
  cases e with
  | tm t => exact congrArg Actual.tm (Term.ren_ren ρ ν ρ' ν' t)
  | cap w => exact congrArg Actual.cap (Cap.ren_ren ρ ν ρ' ν' w)

theorem Actual.ren_id (e : Actual) : e.ren Ren.id Ren.id = e := by
  cases e with
  | tm t => exact congrArg Actual.tm (Term.ren_id t)
  | cap w => exact congrArg Actual.cap (Cap.ren_id w)

theorem List.map_of_eq {α β γ : Type} {f : α → β} {g : β → γ} {h : α → γ} (e : ∀ a, g (f a) = h a) (l : List α) :
    (l.map f).map g = l.map h := by
  rw [List.map_map]; exact List.map_congr_left (fun a _ => e a)

theorem List.map_eq_self {α : Type} {f : α → α} (e : ∀ a, f a = a) (l : List α) : l.map f = l := by
  rw [show f = id from funext e, List.map_id]

theorem Action.ren_ren (ρ ν ρ' ν' : Ren) (a : Action) : (a.ren ρ ν).ren ρ' ν' = a.ren (ρ.comp ρ') (ν.comp ν') := by
  have hl := List.map_of_eq (Term.ren_ren ρ ν ρ' ν')
  have ha := List.map_of_eq (Actual.ren_ren ρ ν ρ' ν')
  have hc := List.map_of_eq (Cap.ren_ren ρ ν ρ' ν')
  cases a <;> simp only [Action.ren, Term.ren_ren, Cap.ren_ren, hl, ha, hc] <;> rfl

theorem Action.ren_id (a : Action) : a.ren Ren.id Ren.id = a := by
  have hl := List.map_eq_self Term.ren_id
  have ha := List.map_eq_self Actual.ren_id
  have hc := List.map_eq_self Cap.ren_id
  cases a <;> simp only [Action.ren, Term.ren_id, Cap.ren_id, hl, ha, hc] <;> rfl

theorem Proc.ren_ren (ρ ν ρ' ν' : Ren) : ∀ P : Proc, (P.ren ρ ν).ren ρ' ν' = P.ren (ρ.comp ρ') (ν.comp ν')
  | .nil => rfl
  | .act a P => by simp only [Proc.ren, Action.ren_ren, Proc.ren_ren ρ ν ρ' ν' P]
  | .ite _ _ P Q => by
    simp only [Proc.ren, List.map_of_eq (Term.ren_ren ρ ν ρ' ν'), Proc.ren_ren ρ ν ρ' ν' P, Proc.ren_ren ρ ν ρ' ν' Q]
  | .par P Q => by simp only [Proc.ren, Proc.ren_ren ρ ν ρ' ν' P, Proc.ren_ren ρ ν ρ' ν' Q]
  | .newc _ _ _ P => by simp only [Proc.ren, Proc.ren_ren ρ ν ρ' ν' P]; rfl
  | .newf _ _ P => by simp only [Proc.ren, Proc.ren_ren ρ ν ρ' ν' P]; rfl
  | .ex _ _ P => by simp only [Proc.ren, Proc.ren_ren ρ ν ρ' ν' P]; rfl
  | .recvc _ _ _ P => by simp only [Proc.ren, Term.ren_ren, Proc.ren_ren ρ ν ρ' ν' P, List.map_map]; rfl
  | .on _ _ _ P Q => by
    simp only [Proc.ren, Term.ren_ren, Proc.ren_ren ρ ν ρ' ν' P, Proc.ren_ren ρ ν ρ' ν' Q, List.map_map]; rfl
  | .newce _ _ _ _ _ P => by simp only [Proc.ren, Proc.ren_ren ρ ν ρ' ν' P]; rfl

theorem Proc.ren_id : ∀ P : Proc, P.ren Ren.id Ren.id = P
  | .nil => rfl
  | .act a P => by simp only [Proc.ren, Action.ren_id, Proc.ren_id P]
  | .ite _ _ P Q => by simp only [Proc.ren, List.map_eq_self Term.ren_id, Proc.ren_id P, Proc.ren_id Q]
  | .par P Q => by simp only [Proc.ren, Proc.ren_id P, Proc.ren_id Q]
  | .newc _ _ _ P => by simp only [Proc.ren, Proc.ren_id P]; rfl
  | .newf _ _ P => by simp only [Proc.ren, Proc.ren_id P]; rfl
  | .ex _ _ P => by simp only [Proc.ren, Proc.ren_id P]; rfl
  | .recvc _ _ _ P => by simp only [Proc.ren, Term.ren_id, Proc.ren_id P, List.map_eq_self (fun x => rfl : ∀ x, Ren.id.f x = x)]; rfl
  | .on _ _ _ P Q => by
    simp only [Proc.ren, Term.ren_id, Proc.ren_id P, Proc.ren_id Q, List.map_eq_self (fun x => rfl : ∀ x, Ren.id.f x = x)]; rfl
  | .newce _ _ _ _ _ P => by simp only [Proc.ren, Proc.ren_id P]; rfl

theorem Branch.rename_rename (π ν π' ν' : Ren) (b : Branch) : (b.rename π ν).rename π' ν' = b.rename (π.comp π') (ν.comp ν') :=
  Prod.ext (List.map_of_eq (Term.ren_ren π ν π' ν') b.1) (Goal.ren_ren π ν π' ν' b.2)

theorem Branch.rename_inv (π ν : Ren) (b : Branch) : (b.rename π ν).rename π.inv ν.inv = b := by
  rw [Branch.rename_rename, Ren.comp_inv, Ren.comp_inv]
  exact Prod.ext (List.map_eq_self Term.ren_id b.1) (Goal.ren_id b.2)

theorem Stack.Same.symm {ν : Ren} : ∀ {Ξ Ξ' : Stack}, Stack.Same ν Ξ Ξ' → Stack.Same ν.inv Ξ' Ξ
  | [], [], _ => trivial
  | [], _ :: _, h | _ :: _, [], h => h.elim
  | b :: Ξ, _ :: Ξ', ⟨⟨π, e⟩, h⟩ => ⟨⟨π.inv, by rw [e, Branch.rename_inv]⟩, Stack.Same.symm h⟩

theorem Stack.Same.trans {ν ν' : Ren} : ∀ {Ξ Ξ' Ξ'' : Stack}, Stack.Same ν Ξ Ξ' → Stack.Same ν' Ξ' Ξ'' → Stack.Same (ν.comp ν') Ξ Ξ''
  | [], [], [], _, _ => trivial
  | [], [], _ :: _, _, h | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ | _ :: _, _ :: _, [], _, h => h.elim
  | b :: Ξ, _ :: Ξ', _ :: Ξ'', ⟨⟨π, e⟩, h⟩, ⟨⟨π', e'⟩, h'⟩ =>
    ⟨⟨π.comp π', by rw [e', e, Branch.rename_rename]⟩, Stack.Same.trans h h'⟩

theorem Term.map_ren_inv (ρ ν : Ren) (ts : List Term) : (ts.map (Term.ren ρ ν)).map (Term.ren ρ.inv ν.inv) = ts := by
  rw [List.map_of_eq (Term.ren_ren ρ ν ρ.inv ν.inv), Ren.comp_inv, Ren.comp_inv, List.map_eq_self Term.ren_id]

theorem Status.Same.symm {ρ ν : Ren} {s s' : Status} (h : s.Same ρ ν s') : s'.Same ρ.inv ν.inv s := by
  cases s <;> cases s' <;> first | exact h.elim | skip
  · trivial
  · exact ⟨Stack.Same.symm h.1, by rw [h.2, Term.map_ren_inv]⟩
  all_goals (cases (show _ = _ from h); exact (ν.gf _).symm)

theorem Status.Same.trans {ρ ν ρ' ν' : Ren} {s s' s'' : Status} (h : s.Same ρ ν s') (h' : s'.Same ρ' ν' s'') :
    s.Same (ρ.comp ρ') (ν.comp ν') s'' := by
  cases s <;> cases s' <;> first | exact h.elim | skip
  all_goals (cases s'' <;> first | exact h'.elim | skip)
  · trivial
  · exact ⟨Stack.Same.trans h.1 h'.1, by rw [h'.2, h.2, List.map_of_eq (Term.ren_ren ρ ν ρ' ν')]⟩
  all_goals (cases (show _ = _ from h); cases (show _ = _ from h'); rfl)

/-- The free names of the one are the free names of the other, renamed. -/
theorem Task.Same.fn {ν : Ren} {t t' : Task} (h : t.Same ν t') : t'.proc.fn = t.proc.fn.map ν.f := by
  obtain ⟨ρ, β, hf, hp, _⟩ := h
  rw [hp, Proc.fn_ren]
  exact List.map_congr_left hf

theorem Task.Same.symm {ν : Ren} {t t' : Task} (h : t.Same ν t') : t'.Same ν.inv t := by
  have hfn := h.fn
  obtain ⟨ρ, β, hf, hp, hs⟩ := h
  refine ⟨ρ.inv, β.inv, fun n hn => ?_, by rw [hp, Proc.ren_ren, Ren.comp_inv, Ren.comp_inv, Proc.ren_id], hs.symm⟩
  rw [hfn] at hn
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hn
  show β.g _ = ν.g _
  rw [ν.gf, ← hf m hm, β.gf]

theorem Task.Same.trans {ν ν' : Ren} {t t' t'' : Task} (h : t.Same ν t') (h' : t'.Same ν' t'') : t.Same (ν.comp ν') t'' := by
  have hfn := h.fn
  obtain ⟨ρ, β, hf, hp, hs⟩ := h
  obtain ⟨ρ', β', hf', hp', hs'⟩ := h'
  refine ⟨ρ.comp ρ', β.comp β', fun n hn => ?_, by rw [hp', hp, Proc.ren_ren], hs.trans hs'⟩
  show β'.f (β.f n) = ν'.f (ν.f n)
  rw [hf n hn]
  exact hf' _ (by rw [hfn]; exact List.mem_map_of_mem hn)

theorem Term.ren_inv_id (ν : Ren) (t : Term) : (t.ren Ren.id ν).ren Ren.id ν.inv = t := by
  rw [Term.ren_ren]
  have h₁ : Ren.id.comp Ren.id = Ren.id := rfl
  rw [h₁]
  exact Term.ren_names_fixed _ t (fun n _ => ν.gf n)

theorem FutVal.ren_inv (ν : Ren) (f : FutVal) : (f.ren ν).ren ν.inv = f := by
  cases f with
  | unbound => rfl
  | val v => exact congrArg FutVal.val (Term.ren_inv_id ν v)
  | err e => rfl

theorem FutVal.ren_ren (ν ν' : Ren) (f : FutVal) : (f.ren ν).ren ν' = f.ren (ν.comp ν') := by
  cases f with
  | unbound => rfl
  | val v => exact congrArg FutVal.val (Term.ren_ren Ren.id ν Ren.id ν' v)
  | err e => rfl

theorem Msg.ren_inv (ν : Ren) (m : Msg) : (m.ren ν).ren ν.inv = m := by
  unfold Msg.ren
  simp only [Term.ren_inv_id, List.map_map]
  have : (ν.inv.f ∘ ν.f) = id := funext ν.gf
  rw [this, List.map_id]

theorem Msg.ren_ren (ν ν' : Ren) (m : Msg) : (m.ren ν).ren ν' = m.ren (ν.comp ν') := by
  unfold Msg.ren
  simp only [Term.ren_ren, List.map_map]
  rfl

theorem MBox.ren_inv (ν : Ren) (mb : MBox) : (mb.ren ν).ren ν.inv = mb := by
  unfold MBox.ren
  simp only [List.map_map, Option.map_map]
  have h₁ : (Msg.ren ν.inv ∘ Msg.ren ν) = id := funext (Msg.ren_inv ν)
  have h₂ : ((fun e : Name × Name => (ν.inv.f e.1, ν.inv.f e.2)) ∘ fun e => (ν.f e.1, ν.f e.2)) = id :=
    funext (fun e => Prod.ext (ν.gf e.1) (ν.gf e.2))
  rw [h₁, h₂, List.map_id, Option.map_id]
  rfl

theorem MBox.ren_ren (ν ν' : Ren) (mb : MBox) : (mb.ren ν).ren ν' = mb.ren (ν.comp ν') := by
  unfold MBox.ren
  simp only [List.map_map, Option.map_map]
  have h₁ : (Msg.ren ν' ∘ Msg.ren ν) = Msg.ren (ν.comp ν') := funext (Msg.ren_ren ν ν')
  rw [h₁]
  rfl

theorem GEntry.ren_inv (γ ν : Ren) (ge : GEntry) : (ge.ren γ ν).ren γ.inv ν.inv = ge := by
  unfold GEntry.ren
  simp only [Option.map_map]
  have h₁ : (γ.inv.f ∘ γ.f) = id := funext γ.gf
  have h₂ : ν.inv.f (ν.f ge.cap) = ge.cap := ν.gf _
  rw [h₁, h₂, Option.map_id]
  rfl

theorem GEntry.ren_ren (γ ν γ' ν' : Ren) (ge : GEntry) : (ge.ren γ ν).ren γ' ν' = ge.ren (γ.comp γ') (ν.comp ν') := by
  unfold GEntry.ren
  simp only [Option.map_map]
  rfl

section Iso

variable {D : Decls} {d : Maps} {S S' : State13}

/-! ### What is there in one state is there in the other -/

theorem Iso.Φ_some (h : Iso D d S S') {φ : Name} {f : FutVal} (hf : S.Φ φ = some f) : S'.Φ (d.ν.f φ) = some (f.ren d.ν) := by
  rw [h.Φ, hf]; rfl

theorem Iso.M_some (h : Iso D d S S') {c : Name} {mb : MBox} (hc : S.M c = some mb) : S'.M (d.ν.f c) = some (mb.ren d.ν) := by
  rw [h.M, hc]; rfl

theorem Iso.T_some (h : Iso D d S S') {i : Ident} {t : Task} (hi : S.T i = some t) :
    ∃ t', S'.T (d.π.f i) = some t' ∧ t.Same d.ν t' := by
  have := h.T i
  rw [hi] at this
  generalize S'.T (d.π.f i) = o at this
  cases this with
  | some hr => exact ⟨_, rfl, hr⟩

theorem Iso.T_none (h : Iso D d S S') {i : Ident} (hi : S.T i = none) : S'.T (d.π.f i) = none := by
  have := h.T i
  rw [hi] at this
  generalize S'.T (d.π.f i) = o at this
  cases this
  rfl

theorem Iso.G_some (h : Iso D d S S') {g : GName} {ge : GEntry} (hg : S.G g = some ge) : S'.G (d.γ.f g) = some (ge.ren d.γ d.ν) := by
  rw [h.G, hg]; rfl

theorem Iso.grp_some (h : Iso D d S S') {i : Ident} {t : Task} (hi : S.T i = some t) {g : GName} (hg : S.grp i = some g) :
    S'.grp (d.π.f i) = some (d.γ.f g) := by
  rw [h.grp i (by rw [hi]; exact Option.some_ne_none _), hg]; rfl

theorem mem_msgNames {ν : Ren} {m : Msg} {n : Name} (h : n ∈ m.v.names ++ m.caps) : ν.f n ∈ (m.ren ν).v.names ++ (m.ren ν).caps := by
  unfold Msg.ren
  simp only [Term.names_ren]
  rw [← List.map_append]
  exact List.mem_map_of_mem h

theorem ends_ren {ν : Ren} {mb : MBox} {cp cm : Name} (h : mb.ends = some (cp, cm)) : (mb.ren ν).ends = some (ν.f cp, ν.f cm) := by
  unfold MBox.ren; rw [h]; rfl

theorem Iso.reach (h : Iso D d S S') {n : Name} (hn : Reach S n) : Reach S' (d.ν.f n) := by
  induction hn with
  | proc hi hn => obtain ⟨t', hi', ht⟩ := h.T_some hi; exact .proc hi' (by rw [ht.fn]; exact List.mem_map_of_mem hn)
  | fut _ hφ hn ih =>
    refine .fut ih (h.Φ_some hφ) ?_
    rw [Term.names_ren]; exact List.mem_map_of_mem hn
  | msgC _ hc hm hn ih => exact .msgC ih (h.M_some hc) (List.mem_map_of_mem hm) (mem_msgNames hn)
  | msgM _ hc he hm hn ih => exact .msgM ih (h.M_some hc) (ends_ren he) (List.mem_map_of_mem hm) (mem_msgNames hn)

theorem Iso.occurs (h : Iso D d S S') {n : Name} (hn : Occurs S n) : Occurs S' (d.ν.f n) := by
  cases hn with
  | proc hi hn => obtain ⟨t', hi', ht⟩ := h.T_some hi; exact .proc hi' (by rw [ht.fn]; exact List.mem_map_of_mem hn)
  | fut hφ hn =>
    refine .fut (h.Φ_some hφ) ?_
    rw [Term.names_ren]; exact List.mem_map_of_mem hn
  | msg hc hm hn => exact .msg (h.M_some hc) (List.mem_map_of_mem hm) (mem_msgNames hn)

theorem Iso.anc (h : Iso D d S S') {g g' : GName} (ha : Anc S g g') : Anc S' (d.γ.f g) (d.γ.f g') := by
  induction ha with
  | refl => exact .refl _
  | up hG hp _ ih => exact .up (h.G_some hG) (by unfold GEntry.ren; rw [hp]; rfl) ih

theorem Iso.hasMember (h : Iso D d S S') {g : GName} (hm : HasMember S g) : HasMember S' (d.γ.f g) := by
  obtain ⟨i, t, g', hi, hg, ha⟩ := hm
  obtain ⟨t', hi', _⟩ := h.T_some hi
  exact ⟨_, _, _, hi', h.grp_some hi hg, h.anc ha⟩

theorem Iso.doomed (h : Iso D d S S') {i : Ident} {t : Task} (hi : S.T i = some t) (hd : Doomed S i) : Doomed S' (d.π.f i) := by
  obtain ⟨g, ge, e, hg, hG, hm⟩ := hd
  exact ⟨_, _, e, h.grp_some hi hg, h.G_some hG, hm⟩

theorem Iso.isEnd (h : Iso D d S S') {n : Name} (hn : S.IsEnd n) : S'.IsEnd (d.ν.f n) := by
  obtain ⟨c, mb, hc, cp, cm, he, hn⟩ := hn
  exact ⟨_, _, h.M_some hc, _, _, ends_ren he, hn.imp (congrArg _) (congrArg _)⟩

/-! ### The way back -/

/-- The bijections from `S'` to `S`. -/
def Maps.inv (d : Maps) : Maps where
  π := d.π.inv
  γ := d.γ.inv
  ν := d.ν.inv

theorem Iso.symm (h : Iso D d S S') : Iso D d.inv S' S where
  ext := fun n hn => by
    have := h.ext n hn
    show d.ν.g n = n
    exact d.ν.g_eq_iff.mpr this.symm
  Φ := fun φ => by
    have := h.Φ (d.ν.g φ)
    rw [d.ν.fg] at this
    show S.Φ (d.ν.g φ) = _
    rw [this, Option.map_map, show (FutVal.ren d.inv.ν ∘ FutVal.ren d.ν) = id from funext (FutVal.ren_inv d.ν), Option.map_id]; rfl
  M := fun c => by
    have := h.M (d.ν.g c)
    rw [d.ν.fg] at this
    show S.M (d.ν.g c) = _
    rw [this, Option.map_map, show (MBox.ren d.inv.ν ∘ MBox.ren d.ν) = id from funext (MBox.ren_inv d.ν), Option.map_id]; rfl
  T := fun j => by
    have := h.T (d.π.g j)
    rw [d.π.fg] at this
    show Option.Rel _ (S'.T j) (S.T (d.π.g j))
    generalize S'.T j = o' at this
    generalize S.T (d.π.g j) = o at this
    cases this with
    | none => exact .none
    | some hr => exact .some hr.symm
  G := fun g => by
    have := h.G (d.γ.g g)
    rw [d.γ.fg] at this
    show S.G (d.γ.g g) = _
    rw [this, Option.map_map, show (GEntry.ren d.inv.γ d.inv.ν ∘ GEntry.ren d.γ d.ν) = id from funext (GEntry.ren_inv d.γ d.ν),
      Option.map_id]; rfl
  grp := fun j hj => by
    have hj' : S.T (d.π.g j) ≠ none := fun e => hj (by have := h.T_none e; rwa [d.π.fg] at this)
    have := h.grp (d.π.g j) hj'
    rw [d.π.fg] at this
    show S.grp (d.π.g j) = _
    rw [this, Option.map_map, show (d.inv.γ.f ∘ d.γ.f) = id from funext d.γ.gf, Option.map_id]; rfl

/-- One after the other. -/
def Maps.comp (d d' : Maps) : Maps where
  π := d.π.comp d'.π
  γ := d.γ.comp d'.γ
  ν := d.ν.comp d'.ν

theorem Iso.trans {d' : Maps} {S₂ : State13} (h : Iso D d S S') (h' : Iso D d' S' S₂) : Iso D (d.comp d') S S₂ where
  ext := fun n hn => by
    show d'.ν.f (d.ν.f n) = n
    rw [h.ext n hn, h'.ext n hn]
  Φ := fun φ => by
    show S₂.Φ (d'.ν.f (d.ν.f φ)) = _
    rw [h'.Φ, h.Φ, Option.map_map]; exact congrArg (fun f => (S.Φ φ).map f) (funext (FutVal.ren_ren d.ν d'.ν))
  M := fun c => by
    show S₂.M (d'.ν.f (d.ν.f c)) = _
    rw [h'.M, h.M, Option.map_map]; exact congrArg (fun f => (S.M c).map f) (funext (MBox.ren_ren d.ν d'.ν))
  T := fun i => by
    have h₁ := h.T i
    have h₂ := h'.T (d.π.f i)
    show Option.Rel _ (S.T i) (S₂.T (d'.π.f (d.π.f i)))
    generalize S.T i = o at h₁
    generalize S'.T (d.π.f i) = o₁ at h₁ h₂
    generalize S₂.T (d'.π.f (d.π.f i)) = o₂ at h₂
    cases h₁ with
    | none => cases h₂; exact .none
    | some r₁ => cases h₂ with | some r₂ => exact .some (r₁.trans r₂)
  G := fun g => by
    show S₂.G (d'.γ.f (d.γ.f g)) = _
    rw [h'.G, h.G, Option.map_map]; exact congrArg (fun f => (S.G g).map f) (funext (GEntry.ren_ren d.γ d.ν d'.γ d'.ν))
  grp := fun i hi => by
    show S₂.grp (d'.π.f (d.π.f i)) = _
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hi
    obtain ⟨t', ht', _⟩ := h.T_some ht
    rw [h'.grp _ (by rw [ht']; exact Option.some_ne_none _), h.grp i hi, Option.map_map]; rfl

/-! ### What the rules read, in both directions -/

theorem Maps.inv_ν (d : Maps) (n : Name) : d.inv.ν.f (d.ν.f n) = n := d.ν.gf n

theorem Iso.reach_iff (h : Iso D d S S') {n : Name} : Reach S' (d.ν.f n) ↔ Reach S n :=
  ⟨fun hn => by have := h.symm.reach hn; rwa [d.inv_ν] at this, h.reach⟩

theorem Iso.occurs_iff (h : Iso D d S S') {n : Name} : Occurs S' (d.ν.f n) ↔ Occurs S n :=
  ⟨fun hn => by have := h.symm.occurs hn; rwa [d.inv_ν] at this, h.occurs⟩

theorem Iso.hasMember_iff (h : Iso D d S S') {g : GName} : HasMember S' (d.γ.f g) ↔ HasMember S g :=
  ⟨fun hm => by have := h.symm.hasMember hm; rwa [show d.inv.γ.f (d.γ.f g) = g from d.γ.gf g] at this, h.hasMember⟩

theorem Iso.doomed_iff (h : Iso D d S S') {i : Ident} {t : Task} (hi : S.T i = some t) : Doomed S' (d.π.f i) ↔ Doomed S i := by
  obtain ⟨t', hi', _⟩ := h.T_some hi
  exact ⟨fun hm => by have := h.symm.doomed hi' hm; rwa [show d.inv.π.f (d.π.f i) = i from d.π.gf i] at this, h.doomed hi⟩

theorem Iso.isEnd_iff (h : Iso D d S S') {n : Name} : S'.IsEnd (d.ν.f n) ↔ S.IsEnd n :=
  ⟨fun hn => by have := h.symm.isEnd hn; rwa [d.inv_ν] at this, h.isEnd⟩

theorem Iso.closed (h : Iso D d S S') {c : Name} (hc : Closed S c) : Closed S' (d.ν.f c) := by
  obtain ⟨mb, hm, hr, he⟩ := hc
  refine ⟨_, h.M_some hm, fun hn => hr (h.reach_iff.mp hn), fun cp cm e => ?_⟩
  unfold MBox.ren at e
  obtain ⟨⟨a, b⟩, e₁, e₂⟩ := Option.map_eq_some_iff.mp e
  cases e₂
  exact fun hn => he a b e₁ (h.reach_iff.mp hn)

theorem Iso.abandoned (h : Iso D d S S') {c : Name} (hc : Abandoned S c) : Abandoned S' (d.ν.f c) := by
  obtain ⟨mb, hm, hr, he⟩ := hc
  refine ⟨_, h.M_some hm, fun hn => hr (h.reach_iff.mp hn), fun cp cm e => ?_⟩
  unfold MBox.ren at e
  obtain ⟨⟨a, b⟩, e₁, e₂⟩ := Option.map_eq_some_iff.mp e
  cases e₂
  exact fun hn => he a b e₁ (h.reach_iff.mp hn)

theorem Iso.plainlyAbandoned (h : Iso D d S S') {c : Name} (hc : PlainlyAbandoned S c) : PlainlyAbandoned S' (d.ν.f c) := by
  obtain ⟨mb, hm, hr, he⟩ := hc
  refine ⟨_, h.M_some hm, fun hn => hr (h.occurs_iff.mp hn), fun cp cm e => ?_⟩
  unfold MBox.ren at e
  obtain ⟨⟨a, b⟩, e₁, e₂⟩ := Option.map_eq_some_iff.mp e
  cases e₂
  exact fun hn => he a b e₁ (h.occurs_iff.mp hn)

theorem Iso.closed_iff (h : Iso D d S S') {c : Name} : Closed S' (d.ν.f c) ↔ Closed S c :=
  ⟨fun hn => by have := h.symm.closed hn; rwa [d.inv_ν] at this, h.closed⟩

theorem Iso.abandoned_iff (h : Iso D d S S') {c : Name} : Abandoned S' (d.ν.f c) ↔ Abandoned S c :=
  ⟨fun hn => by have := h.symm.abandoned hn; rwa [d.inv_ν] at this, h.abandoned⟩

theorem Iso.plainlyAbandoned_iff (h : Iso D d S S') {c : Name} : PlainlyAbandoned S' (d.ν.f c) ↔ PlainlyAbandoned S c :=
  ⟨fun hn => by have := h.symm.plainlyAbandoned hn; rwa [d.inv_ν] at this, h.plainlyAbandoned⟩

/-! ### Settling -/

/-- Two groups without a member have not the same capability. In a well-typed state no two groups have. -/
def CapsApart (S : State13) : Prop :=
  ∀ g g' ge ge', S.G g = some ge → S.G g' = some ge' → ¬ HasMember S g → ¬ HasMember S g' → ge.cap = ge'.cap → g = g'

theorem Err.toTerm_ren (ρ ν : Ren) : ∀ e : Err, e.toTerm.ren ρ ν = e.toTerm
  | .fail | .closed | .dropped | .aborted => rfl
  | .poisoned e => by simp only [Err.toTerm, Term.ren, Term.renL, Err.toTerm_ren ρ ν e]

theorem outcomeOf_ren (ρ ν : Ren) (m : Option Err) : (outcomeOf m).ren ρ ν = outcomeOf m := by
  cases m with
  | none => rfl
  | some e => simp only [outcomeOf, Term.ren, Term.renL, Err.toTerm_ren]

/-- The future of a group that ends. -/
theorem settle_ended {S : State13} (hS : CapsApart S) {g : GName} {ge : GEntry} (hg : S.G g = some ge) (hm : ¬ HasMember S g) :
    (settle S).Φ ge.cap = some (.val (outcomeOf ge.mark)) := by
  obtain ⟨g', ge', h₁, h₂, h₃, e⟩ := settle_group ⟨g, ge, hg, rfl, hm⟩
  cases hS _ _ _ _ h₁ hg h₃ hm h₂
  rw [hg] at h₁
  cases h₁
  exact e

theorem Iso.ended (h : Iso D d S S') {φ : Name} (hg : ∃ g ge, S.G g = some ge ∧ ge.cap = φ ∧ ¬ HasMember S g) :
    ∃ g ge, S'.G g = some ge ∧ ge.cap = d.ν.f φ ∧ ¬ HasMember S' g := by
  obtain ⟨g, ge, h₁, h₂, h₃⟩ := hg
  exact ⟨_, _, h.G_some h₁, congrArg d.ν.f h₂, fun hm => h₃ (h.hasMember_iff.mp hm)⟩

theorem Iso.dropped (h : Iso D d S S') {φ : Name} (hd : ∃ c mb m, S.M c = some mb ∧ Abandoned S c ∧ m ∈ mb.q ∧ φ ∈ m.caps) :
    ∃ c mb m, S'.M c = some mb ∧ Abandoned S' c ∧ m ∈ mb.q ∧ d.ν.f φ ∈ m.caps := by
  obtain ⟨c, mb, m, h₁, h₂, h₃, h₄⟩ := hd
  exact ⟨_, _, _, h.M_some h₁, h.abandoned h₂, List.mem_map_of_mem h₃, List.mem_map_of_mem h₄⟩

theorem Iso.capsApart (h : Iso D d S S') (hS : CapsApart S) : CapsApart S' := by
  intro g g' ge ge' hg hg' hm hm' e
  have h₁ := h.symm.G_some hg
  have h₂ := h.symm.G_some hg'
  have := hS _ _ _ _ h₁ h₂ (fun hn => hm (h.symm.hasMember_iff.mp hn)) (fun hn => hm' (h.symm.hasMember_iff.mp hn))
    (congrArg d.inv.ν.f e)
  exact d.inv.γ.f_inj this

/-- **Settling goes through the renaming.** -/
theorem Iso.settle (h : Iso D d S S') (hS : CapsApart S) : Iso D d (settle S) (settle S') where
  ext := h.ext
  Φ := fun φ => by
    by_cases hg : ∃ g ge, S.G g = some ge ∧ ge.cap = φ ∧ ¬ HasMember S g
    · obtain ⟨g, ge, h₁, rfl, h₃⟩ := hg
      rw [settle_ended hS h₁ h₃]
      have := settle_ended (h.capsApart hS) (h.G_some h₁) (fun hm => h₃ (h.hasMember_iff.mp hm))
      refine Eq.trans this ?_
      show some (FutVal.val (outcomeOf ge.mark)) = some (.val ((outcomeOf ge.mark).ren _ _))
      rw [outcomeOf_ren]
    · have hg' : ¬ ∃ g ge, S'.G g = some ge ∧ ge.cap = d.ν.f φ ∧ ¬ HasMember S' g := fun hn => by
        have := h.symm.ended hn
        rw [d.inv_ν] at this; exact hg this
      by_cases hd : ∃ c mb m, S.M c = some mb ∧ Abandoned S c ∧ m ∈ mb.q ∧ φ ∈ m.caps
      · rw [settle_dropped hg hd, settle_dropped hg' (h.dropped hd)]; rfl
      · have hd' : ¬ ∃ c mb m, S'.M c = some mb ∧ Abandoned S' c ∧ m ∈ mb.q ∧ d.ν.f φ ∈ m.caps := fun hn => by
          have := h.symm.dropped hn
          rw [d.inv_ν] at this; exact hd this
        rw [settle_same hg hd, settle_same hg' hd', h.Φ]
  M := fun c => by
    show (S'.M (d.ν.f c)).map _ = ((S.M c).map _).map _
    rw [h.M, Option.map_map, Option.map_map]
    cases S.M c with
    | none => rfl
    | some mb =>
      simp only [Option.map_some, Function.comp]
      by_cases ha : Abandoned S c
      · rw [ite_eq_left ha, ite_eq_left (h.abandoned ha)]; rfl
      · rw [ite_eq_right ha, ite_eq_right (fun hn => ha (h.abandoned_iff.mp hn))]
  T := h.T
  G := fun g => by
    classical
    have e : ∀ (S : State13) g, (StreamLog.settle S).G g = if HasMember S g then S.G g else none := fun S g => by
      show (@ite _ _ _ _ _) = _
      congr
    rw [e, e]
    by_cases hm : HasMember S g
    · rw [ite_eq_left hm, ite_eq_left (h.hasMember hm), h.G]
    · rw [ite_eq_right hm, ite_eq_right (fun hn => hm (h.hasMember_iff.mp hn))]; rfl
  grp := h.grp

end Iso

end StreamLog
