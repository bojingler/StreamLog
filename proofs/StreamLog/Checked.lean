/-
StreamLog v0.13.16: **a program as it is read, and whether it meets what the theorems ask.**

The theorems of §4, the checker of runs (`trace_checked`) and that of all runs (`traces_exact`, `fed_exact`) hold for programs that are
well-formed and well-typed. `Written` is a program as finite lists, as it comes from a file, and `Written.checked` a function that says whether
it is such a program: **if it says yes, every hypothesis holds** (`Written.standing`, `Written.start_ok`). So the theorems at the end have no
hypothesis on the program but that this function has said yes.

It may say no to a program that is well-typed (`TypeCheck`). What is left to trust is that the lists are those of the file, and that the rules in
Lean are those of the specification.
-/
import StreamLog.TypeCheck
import StreamLog.Explore13

namespace StreamLog

/-! ### The instances of a program -/

/-- The instance at a call in a clause: parameters that are not listed stand for themselves. -/
def Inst.leave (ps : List TParam) (σ : Inst) : Inst := fun π => if π ∈ ps then σ π else .param π

/-- The instance at a call in the initial process: parameters that are not listed stand for `int`. -/
def Inst.close (ps : List TParam) (σ : Inst) : Inst := fun π => if π ∈ ps then σ π else .base .int

theorem Inst.leave_within (ps : List TParam) (σ : Inst) : (Inst.leave ps σ).Within ps := fun π h => .inl (by simp [Inst.leave, h])
theorem Inst.close_on (ps : List TParam) (σ : Inst) : (Inst.close ps σ).On ps := fun π h => by simp [Inst.close, h]

def Ref.mapInst (f : Inst → Inst) (r : Ref) : Ref := ⟨r.sym, f r.inst⟩

def PredSym.mapInst (f : Inst → Inst) : PredSym → PredSym
  | .user r => .user (r.mapInst f)
  | .builtin b => .builtin b

def Goal.mapInst (f : Inst → Inst) : Goal → Goal
  | .nil => .nil
  | .unify t u G => .unify t u (G.mapInst f)
  | .call p ū G => .call (p.mapInst f) ū (G.mapInst f)
  | .ex x τ G => .ex x τ (G.mapInst f)
  | .neg p ū G => .neg (p.mapInst f) ū (G.mapInst f)
  | .agg k d zs p ū G => .agg k d zs (p.mapInst f) ū (G.mapInst f)

def Action.mapInst (f : Inst → Inst) : Action → Action
  | .call q es => .call (q.mapInst f) es
  | .spawn q es => .spawn (q.mapInst f) es
  | .group w q es => .group w (q.mapInst f) es
  | .once p ū => .once (p.mapInst f) ū
  | .all kd d t p ū => .all kd d t (p.mapInst f) ū
  | a => a

def Proc.mapInst (f : Inst → Inst) : Proc → Proc
  | .nil => .nil
  | .act a P => .act (a.mapInst f) (P.mapInst f)
  | .ite p ū P Q => .ite (p.mapInst f) ū (P.mapInst f) (Q.mapInst f)
  | .par P Q => .par (P.mapInst f) (Q.mapInst f)
  | .newc c τ κ P => .newc c τ κ (P.mapInst f)
  | .newf φ τ P => .newf φ τ (P.mapInst f)
  | .ex x τ P => .ex x τ (P.mapInst f)
  | .recvc k x ys P => .recvc k x ys (P.mapInst f)
  | .on k x ys P Q => .on k x ys (P.mapInst f) (Q.mapInst f)
  | .newce c cp cm τ κ P => .newce c cp cm τ κ (P.mapInst f)

theorem PredSym.refs_mapInst (f : Inst → Inst) (p : PredSym) : (p.mapInst f).refs = p.refs.map (Ref.mapInst f) := by cases p <;> rfl

theorem Goal.refs_mapInst (f : Inst → Inst) : ∀ G : Goal, (G.mapInst f).refs = G.refs.map (Ref.mapInst f)
  | .nil => rfl
  | .unify _ _ G | .ex _ _ G => Goal.refs_mapInst f G
  | .call p _ G | .neg p _ G | .agg _ _ _ p _ G => by
    simp only [Goal.mapInst, Goal.refs, PredSym.refs_mapInst, Goal.refs_mapInst f G, List.map_append]

theorem Action.refs_mapInst (f : Inst → Inst) (a : Action) : (a.mapInst f).refs = a.refs.map (Ref.mapInst f) := by
  cases a <;> first | rfl | exact PredSym.refs_mapInst f _

theorem Proc.refs_mapInst (f : Inst → Inst) : ∀ P : Proc, (P.mapInst f).refs = P.refs.map (Ref.mapInst f)
  | .nil => rfl
  | .act a P => by simp only [Proc.mapInst, Proc.refs, Action.refs_mapInst, Proc.refs_mapInst f P, List.map_append]
  | .ite p _ P Q => by
    simp only [Proc.mapInst, Proc.refs, PredSym.refs_mapInst, Proc.refs_mapInst f P, Proc.refs_mapInst f Q, List.map_append]
  | .par P Q | .on _ _ _ P Q => by simp only [Proc.mapInst, Proc.refs, Proc.refs_mapInst f P, Proc.refs_mapInst f Q, List.map_append]
  | .newc _ _ _ P | .newf _ _ P | .ex _ _ P | .recvc _ _ _ P | .newce _ _ _ _ _ P => Proc.refs_mapInst f P

theorem refs_leave {l : List Ref} (ps : List TParam) : refsWithin ps (l.map (Ref.mapInst (Inst.leave ps))) := by
  intro q hq
  obtain ⟨q₀, _, rfl⟩ := List.mem_map.mp hq
  exact Inst.leave_within ps _

theorem refs_close {l : List Ref} (ps : List TParam) : refsOn ps (l.map (Ref.mapInst (Inst.close ps))) := by
  intro q hq
  obtain ⟨q₀, _, rfl⟩ := List.mem_map.mp hq
  exact Inst.close_on ps _

/-! ### The program -/

theorem lookup_entry {α β : Type _} [BEq α] [LawfulBEq α] {b : α} {r : β} : ∀ {l : List (α × β)}, l.lookup b = some r → (b, r) ∈ l
  | [], h => by cases h
  | (c, r') :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i e
      cases h
      rw [eq_of_beq e]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_entry h)

/-- A program as lists. The last four are found by whoever reads it: wrong ones make `checked` say no. -/
structure Written where
  /-- data types with their parameters -/
  datas : List (Sym × List TParam)
  /-- constants, each with its data type -/
  consts : List (Sym × Sym)
  /-- constructors, each with the types of its arguments and its data type -/
  cons : List (Sym × List Ty × Sym)
  /-- the place of each constant and constructor in its declaration (§1.2) -/
  ranks : List (Sym × Nat)
  ext : List (Name × Ty)
  /-- the signatures of predicates and tables -/
  sigs : List (Sym × List (IO × Ty))
  /-- their clauses; the rows of a table are clauses -/
  clauses : List (Sym × List (List Var × Goal))
  procs : List (Sym × List ParamTy × List Var × Proc)
  main : Proc
  /-- the type parameters of the declarations -/
  ps : List TParam
  /-- the level of each predicate (§1.6) -/
  levels : List (Sym × Nat)
  /-- the number of the group of each predicate (§1.9) -/
  groups : List (Sym × Nat)
  /-- the predicates that bulk queries ask, each with those that it uses -/
  bulk : List (Sym × List Sym)

namespace Written

variable (W : Written)

def rank (g : Sym) : Nat := (W.ranks.lookup g).getD 0
def level (p : Sym) : Nat := (W.levels.lookup p).getD 0
def group (p : Sym) : Nat := (W.groups.lookup p).getD 0

/-- The constructors, for the functions that go through them. -/
def conNames : List Sym := W.cons.map Prod.fst

def cls (p : Sym) : List (List Var × Goal) := ((W.clauses.lookup p).getD []).map (fun c => (c.1, c.2.mapInst (Inst.leave W.ps)))

/-- The initial process. -/
def start : Proc := W.main.mapInst (Inst.close W.ps)

def decls : Decls where
  dataParams := fun δ => W.datas.lookup δ
  constOf := fun a => W.consts.lookup a
  conSig := fun g => W.cons.lookup g
  predSig := fun p => W.sigs.lookup p
  procSig := fun q => (W.procs.lookup q).map Prod.fst
  gpuEligible := fun p => p ∈ W.bulk.map Prod.fst
  ext := fun c => W.ext.lookup c
  procClause := fun q => (W.procs.lookup q).map (fun x => (x.2.1, x.2.2.mapInst (Inst.leave W.ps)))
  builtinSig := tableSig W.rank

def program : Program where
  D := W.decls
  predVariants := clauseVariants W.decls W.cls
  procVariant := procVariants W.decls
  lt := Term.Prec W.rank
  bulkExt := fun _ _ => False
  interp := tableInterp W.rank
  completions := tableRun W.rank
  aggregate := aggOf W.rank

theorem conNames_all (g : Sym) (h : W.decls.conSig g ≠ none) : g ∈ W.conNames := by
  cases e : W.decls.conSig g with
  | none => exact (h e).elim
  | some x => exact List.mem_map_of_mem (lookup_entry (l := W.cons) e)

end Written

/-! ### Single checks -/

/-- Whether the type has a value (§1.2), as far as the steps reach. -/
def Ty.inhabB (D : Decls) (cons consts : List Sym) : Nat → Ty → Bool
  | _, .base _ | _, .set _ => true
  | n + 1, .data δ targs =>
    (match D.dataParams δ with
    | some πs => decide (targs.length = πs.length) && instFreeB D cons πs targs &&
        (consts.any (fun a => decide (D.constOf a = some δ)) ||
          cons.any (fun g => match D.conSig g with
            | some (τs, δ') => decide (δ' = δ) && (τs.map (Ty.isubst (instOf πs targs))).all (Ty.inhabB D cons consts n)
            | none => false))
    | none => false)
  | _, _ => false

theorem Ty.inhabB_sound {D : Decls} {cons consts : List Sym} (hc : ∀ g, D.conSig g ≠ none → g ∈ cons) : ∀ (n : Nat) (τ : Ty),
    τ.inhabB D cons consts n = true → τ.Inhab D := by
  intro n
  induction n with
  | zero => intro τ h; cases τ <;> first | exact .base _ | exact .set _ | (simp [Ty.inhabB] at h)
  | succ n ih =>
    intro τ h
    cases τ with
    | base b => exact .base b
    | set τ => exact .set τ
    | data δ targs =>
      unfold Ty.inhabB at h
      split at h
      case h_2 => cases h
      rename_i πs hπ
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
      rcases h₃ with h₃ | h₃
      · obtain ⟨a, _, ha⟩ := List.any_eq_true.mp h₃
        exact .const (by simpa using ha) hπ h₁ (instFreeB_sound hc h₂)
      · obtain ⟨g, _, hg⟩ := List.any_eq_true.mp h₃
        split at hg
        case h_2 => cases hg
        rename_i τs δ' hg'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
        obtain ⟨rfl, hg⟩ := hg
        exact .con ⟨τs, πs, hg', hπ, h₁, instFreeB_sound hc h₂, rfl⟩ (fun τ hτ => ih τ (List.all_eq_true.mp hg τ hτ))
    | _ => simp [Ty.inhabB] at h

def PredSym.belowB (ℓ : Sym → Nat) (L : Nat) : PredSym → Bool
  | .builtin _ => true
  | .user r => decide (ℓ r.sym < L)

def Goal.stratB (ℓ : Sym → Nat) (L : Nat) : Goal → Bool
  | .nil => true
  | .unify _ _ G | .ex _ _ G | .call (.builtin _) _ G => G.stratB ℓ L
  | .call (.user r) _ G => decide (ℓ r.sym ≤ L) && G.stratB ℓ L
  | .neg q _ G | .agg _ _ _ q _ G => q.belowB ℓ L && G.stratB ℓ L

theorem PredSym.belowB_sound {ℓ : Sym → Nat} {L : Nat} {q : PredSym} (h : q.belowB ℓ L = true) : q.Below ℓ L := by
  cases q with
  | builtin _ => exact trivial
  | user r => exact of_decide_eq_true (p := ℓ r.sym < L) h

theorem Goal.stratB_sound {ℓ : Sym → Nat} {L : Nat} : ∀ {G : Goal}, G.stratB ℓ L = true → G.Strat ℓ L
  | .nil, _ => trivial
  | .unify _ _ G, h | .ex _ _ G, h | .call (.builtin _) _ G, h => Goal.stratB_sound (G := G) h
  | .call (.user r) _ G, h => by
    simp only [Goal.stratB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, Goal.stratB_sound (G := G) h.2⟩
  | .neg q _ G, h | .agg _ _ _ q _ G, h => by
    simp only [Goal.stratB, Bool.and_eq_true] at h
    exact ⟨PredSym.belowB_sound h.1, Goal.stratB_sound (G := G) h.2⟩

def Proc.seqB : Proc → Bool
  | .nil => true
  | .par _ _ => false
  | .ite _ _ P Q | .on _ _ _ P Q => P.seqB && Q.seqB
  | .act _ P | .newc _ _ _ P | .newf _ _ P | .ex _ _ P | .recvc _ _ _ P | .newce _ _ _ _ _ P => P.seqB

theorem Proc.seqB_sound : ∀ {P : Proc}, P.seqB = true → P.Seq
  | .nil, _ => trivial
  | .par _ _, h => by cases h
  | .ite _ _ P Q, h | .on _ _ _ P Q, h => by
    simp only [Proc.seqB, Bool.and_eq_true] at h
    exact ⟨Proc.seqB_sound (P := P) h.1, Proc.seqB_sound (P := Q) h.2⟩
  | .act _ P, h | .newc _ _ _ P, h | .newf _ _ P, h | .ex _ _ P, h | .recvc _ _ _ P, h | .newce _ _ _ _ _ P, h => Proc.seqB_sound (P := P) h

/-- The instance has value types only (§1.9). -/
def Ref.noMsgB (ps : List TParam) (q : Ref) : Bool := ps.all (fun π => (q.inst π).notMsgB)

theorem Ref.noMsgB_sound {ps : List TParam} {q : Ref} (hq : q.inst.Within ps) (h : q.noMsgB ps = true) : q.inst.NoMsg := by
  intro π
  by_cases hπ : π ∈ ps
  · exact Ty.notMsgB_sound (List.all_eq_true.mp h π hπ)
  · intro a b e
    rcases hq π hπ with h | h <;> rw [h] at e <;> cases e

theorem Action.qrefs_sub {a : Action} {q : Ref} (h : q ∈ a.qrefs) : q ∈ a.refs := by
  cases a <;> first | exact h | cases h

theorem Proc.qrefs_sub : ∀ {P : Proc} {q : Ref}, q ∈ P.qrefs → q ∈ P.refs
  | .nil, _, h => by cases h
  | .act a P, q, h => by
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ (Action.qrefs_sub h)
    · exact List.mem_append_right _ (Proc.qrefs_sub h)
  | .ite p _ P Q, q, h => by
    refine List.mem_append_right _ ?_
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ (Proc.qrefs_sub h)
    · exact List.mem_append_right _ (Proc.qrefs_sub h)
  | .par P Q, q, h | .on _ _ _ P Q, q, h => by
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ (Proc.qrefs_sub h)
    · exact List.mem_append_right _ (Proc.qrefs_sub h)
  | .newc _ _ _ P, _, h | .newf _ _ P, _, h | .ex _ _ P, _, h | .recvc _ _ _ P, _, h | .newce _ _ _ _ _ P, _, h => Proc.qrefs_sub (P := P) h

/-- Every written type is closed, and so is every instance. -/
def Ref.closedB (ps : List TParam) (q : Ref) : Bool := ps.all (fun π => (q.inst π).params.isEmpty)

theorem Ref.closedB_sound {ps : List TParam} {q : Ref} (hq : q.inst.On ps) (h : q.closedB ps = true) : q.TClosed := by
  intro π
  by_cases hπ : π ∈ ps
  · exact List.isEmpty_iff.mp (List.all_eq_true.mp h π hπ)
  · show (q.inst π).params = []
    rw [hq π hπ]; rfl

/-- The types at the binders of a process. -/
def Proc.types : Proc → List Ty
  | .nil => []
  | .act _ P | .recvc _ _ _ P => P.types
  | .ite _ _ P Q | .par P Q | .on _ _ _ P Q => P.types ++ Q.types
  | .newc _ τ _ P | .newf _ τ P | .ex _ τ P | .newce _ _ _ τ _ P => τ :: P.types

theorem Proc.tclosed_of : ∀ {P : Proc}, (∀ q, q ∈ P.refs → q.TClosed) → (∀ τ, τ ∈ P.types → τ.Closed) → P.TClosed := by
  have pred : ∀ {p : PredSym}, (∀ q, q ∈ p.refs → q.TClosed) → p.TClosed := by
    intro p h
    cases p with
    | builtin _ => exact trivial
    | user r => exact h r List.mem_cons_self
  intro P
  induction P with
  | nil => intro _ _; trivial
  | act a P ih =>
    intro hr ht
    refine ⟨?_, ih (fun q hq => hr q (List.mem_append_right _ hq)) ht⟩
    have hr := fun q hq => hr q (List.mem_append_left (bs := P.refs) hq)
    cases a <;> first | exact trivial | exact hr _ List.mem_cons_self | exact pred hr
  | ite p _ P Q ih₁ ih₂ =>
    intro hr ht
    exact ⟨pred (fun q hq => hr q (List.mem_append_left _ hq)),
      ih₁ (fun q hq => hr q (List.mem_append_right _ (List.mem_append_left _ hq))) (fun τ h => ht τ (List.mem_append_left _ h)),
      ih₂ (fun q hq => hr q (List.mem_append_right _ (List.mem_append_right _ hq))) (fun τ h => ht τ (List.mem_append_right _ h))⟩
  | par P Q ih₁ ih₂ | on _ _ _ P Q ih₁ ih₂ =>
    intro hr ht
    exact ⟨ih₁ (fun q hq => hr q (List.mem_append_left _ hq)) (fun τ h => ht τ (List.mem_append_left _ h)),
      ih₂ (fun q hq => hr q (List.mem_append_right _ hq)) (fun τ h => ht τ (List.mem_append_right _ h))⟩
  | recvc _ _ _ P ih => intro hr ht; exact ih hr ht
  | newc _ τ _ P ih | newf _ τ P ih | ex _ τ P ih | newce _ _ _ τ _ P ih =>
    intro hr ht
    exact ⟨ht τ List.mem_cons_self, ih hr (fun τ' h => ht τ' (List.mem_cons_of_mem _ h))⟩

/-! ### Eligibility (§3.6) -/

def Ty.isBaseB : Ty → Bool
  | .base _ => true
  | _ => false

theorem Ty.isBaseB_iff {τ : Ty} : τ.isBaseB = true ↔ τ.IsBase := by
  constructor
  · intro h; cases τ <;> first | exact ⟨_, rfl⟩ | cases h
  · rintro ⟨b, rfl⟩; rfl

def Ty.isEnumB (D : Decls) (cons : List Sym) : Ty → Bool
  | .data δ _ => cons.all (fun g => match D.conSig g with | some (τs, δ') => decide (δ' ≠ δ) || τs.isEmpty | none => true)
  | _ => false

theorem Ty.isEnumB_sound {D : Decls} {cons : List Sym} (hc : ∀ g, D.conSig g ≠ none → g ∈ cons) {τ : Ty} (h : τ.isEnumB D cons = true) :
    τ.IsEnum D := by
  cases τ with
  | data δ targs =>
    refine ⟨δ, targs, rfl, fun g τs hg => ?_⟩
    have := List.all_eq_true.mp h g (hc g (by rw [hg]; exact Option.some_ne_none _))
    rw [hg] at this
    simpa using this
  | _ => cases h

def Ty.isRecordB (D : Decls) (cons : List Sym) : Ty → Bool
  | .data δ targs => cons.all (fun g => match D.conSig g, D.dataParams δ with
    | some (τs, δ'), some πs => decide (δ' ≠ δ) || (τs.map (Ty.isubst (instOf πs targs))).all (fun τ => τ.isBaseB || τ.isEnumB D cons)
    | _, _ => true)
  | _ => false

theorem Ty.isRecordB_sound {D : Decls} {cons : List Sym} (hc : ∀ g, D.conSig g ≠ none → g ∈ cons) {τ : Ty} (h : τ.isRecordB D cons = true) :
    τ.IsRecord D := by
  cases τ with
  | data δ targs =>
    refine ⟨δ, targs, rfl, fun g τs hg τ' hτ' => ?_⟩
    obtain ⟨τs₀, πs, hg₀, hπ, _, _, rfl⟩ := hg
    have := List.all_eq_true.mp h g (hc g (by rw [hg₀]; exact Option.some_ne_none _))
    rw [hg₀, hπ] at this
    simp only [Bool.or_eq_true, decide_eq_true_eq, ne_eq, not_true_eq_false, false_or] at this
    have := List.all_eq_true.mp this τ' hτ'
    rw [Bool.or_eq_true] at this
    exact this.imp Ty.isBaseB_iff.mp (Ty.isEnumB_sound hc)
  | _ => cases h

def Ty.isRowB (D : Decls) (cons : List Sym) (τ : Ty) : Bool :=
  τ.params.isEmpty && τ.freeB D cons && (τ.isBaseB || τ.isEnumB D cons || τ.isRecordB D cons)

theorem Ty.isRowB_sound {D : Decls} {cons : List Sym} (hc : ∀ g, D.conSig g ≠ none → g ∈ cons) {τ : Ty} (h : τ.isRowB D cons = true) :
    τ.IsRow D := by
  simp only [Ty.isRowB, Bool.and_eq_true, Bool.or_eq_true] at h
  refine ⟨List.isEmpty_iff.mp h.1.1, Ty.freeB_sound hc h.1.2, ?_⟩
  rcases h.2 with (h | h) | h
  · exact .inl (Ty.isBaseB_iff.mp h)
  · exact .inr (.inl (Ty.isEnumB_sound hc h))
  · exact .inr (.inr (Ty.isRecordB_sound hc h))

def Term.constLikeB : Term → Bool
  | .const _ | .con _ [] => true
  | _ => false

theorem Term.constLikeB_sound {t : Term} (h : t.constLikeB = true) : t.ConstLike := by
  unfold Term.constLikeB at h
  split at h
  · exact trivial
  · exact trivial
  · cases h

def Term.simpleB (rel : List Var) : Term → Bool
  | .var x => decide (x ∉ rel)
  | t => t.constLikeB

theorem Term.simpleB_sound {rel : List Var} {t : Term} (h : t.simpleB rel = true) : t.Simple rel := by
  unfold Term.simpleB at h
  split at h
  · exact .inl ⟨_, rfl, of_decide_eq_true h⟩
  · exact .inr (Term.constLikeB_sound h)

def Term.rowPatternB (D : Decls) (cons : List Sym) (rel : List Var) (τ : Ty) (t : Term) : Bool :=
  ((τ.isBaseB || τ.isEnumB D cons) && t.simpleB rel) ||
    (τ.isRecordB D cons && (t.constLikeB || (match t with | .con _ ts => ts.all (Term.simpleB rel) | _ => false)))

theorem Term.rowPatternB_sound {D : Decls} {cons : List Sym} (hc : ∀ g, D.conSig g ≠ none → g ∈ cons) {rel : List Var} {τ : Ty} {t : Term}
    (h : t.rowPatternB D cons rel τ = true) : t.RowPattern D rel τ := by
  simp only [Term.rowPatternB, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact .inl ⟨h₁.imp Ty.isBaseB_iff.mp (Ty.isEnumB_sound hc), Term.simpleB_sound h₂⟩
  · refine .inr ⟨Ty.isRecordB_sound hc h₁, h₂.imp Term.constLikeB_sound (fun h => ?_)⟩
    split at h
    · exact ⟨_, _, rfl, fun u hu => Term.simpleB_sound (List.all_eq_true.mp h u hu)⟩
    · cases h

def Decls.flatCallB (D : Decls) (rel : List Var) (r : Ref) (ū : List Term) : Bool :=
  match D.predSig r.sym with
  | some sig => (pick .inp (sig.map Prod.fst) ū).all (fun u => match u with | .var x => decide (x ∈ rel) | _ => false) &&
      (pick .out (sig.map Prod.fst) ū).all (Term.simpleB rel)
  | none => false

theorem Decls.flatCallB_sound {D : Decls} {rel : List Var} {r : Ref} {ū : List Term} (h : D.flatCallB rel r ū = true) : D.FlatCall rel r ū := by
  unfold Decls.flatCallB at h
  split at h
  case h_2 => cases h
  rename_i sig hs
  rw [Bool.and_eq_true] at h
  refine ⟨sig, hs, fun u hu => ?_, fun u hu => Term.simpleB_sound (List.all_eq_true.mp h.2 u hu)⟩
  have := List.all_eq_true.mp h.1 u hu
  split at this
  · exact ⟨_, of_decide_eq_true this, rfl⟩
  · cases this

def Decls.flatMemberB (D : Decls) (cons : List Sym) (sig : List (IO × Ty)) (ys : List Var) (b : Sym) (ū : List Term) : Bool :=
  decide (b = "member") && decide (D.builtinSig b = some memberSchema) &&
    (match ū with
    | [t, .var s] => (sig.zip ys).any (fun e => match e with
        | ((.inp, .set τ), y) => decide (y = s) && t.rowPatternB D cons (relParams sig ys) τ
        | _ => false)
    | _ => false)

theorem Decls.flatMemberB_sound {D : Decls} {cons : List Sym} (hc : ∀ g, D.conSig g ≠ none → g ∈ cons) {sig : List (IO × Ty)} {ys : List Var}
    {b : Sym} {ū : List Term} (h : D.flatMemberB cons sig ys b ū = true) : D.FlatMember sig ys b ū := by
  simp only [Decls.flatMemberB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
  refine ⟨h₁, h₂, ?_⟩
  split at h₃
  · rename_i t s
    obtain ⟨e, he, h₄⟩ := List.any_eq_true.mp h₃
    split at h₄
    · rename_i τ y
      rw [Bool.and_eq_true, decide_eq_true_eq] at h₄
      obtain ⟨rfl, h₄⟩ := h₄
      exact ⟨t, y, τ, rfl, he, Term.rowPatternB_sound hc h₄⟩
    · cases h₄
  · cases h₃

def Decls.computingB (D : Decls) (b : Sym) : Bool :=
  decide (b ≠ "member") && (match D.builtinSig b with
    | some sch => sch.any (fun e => decide (e.1 = .out)) && sch.all (fun e => e.2.isBaseB)
    | none => false)

theorem Decls.computingB_iff {D : Decls} {b : Sym} : D.computingB b = true ↔ D.Computing b := by
  unfold Decls.computingB Decls.Computing
  rw [Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro h
    split at h
    · rename_i sch hs
      rw [Bool.and_eq_true] at h
      obtain ⟨e, he, h₁⟩ := List.any_eq_true.mp h.1
      exact ⟨sch, hs, ⟨e, he, of_decide_eq_true h₁⟩, fun e he => Ty.isBaseB_iff.mp (List.all_eq_true.mp h.2 e he)⟩
    · cases h
  · rintro ⟨sch, hs, ⟨e, he, h₁⟩, h₂⟩
    rw [hs]
    simp only [Bool.and_eq_true]
    exact ⟨List.any_eq_true.mpr ⟨e, he, decide_eq_true h₁⟩, List.all_eq_true.mpr (fun e he => Ty.isBaseB_iff.mpr (h₂ e he))⟩

def Decls.flatTestB (D : Decls) (rel : List Var) (b : Sym) (ū : List Term) : Bool :=
  (match D.builtinSig b with | some sch => sch.all (fun e => decide (e.1 = .inp)) | none => false) && ū.all (Term.simpleB rel)

def Decls.flatAtomB (D : Decls) (cons : List Sym) (sig : List (IO × Ty)) (ys : List Var) (p : PredSym) (ū : List Term) : Bool :=
  match p with
  | .user r => D.flatCallB (relParams sig ys) r ū
  | .builtin b => D.flatTestB (relParams sig ys) b ū || D.flatMemberB cons sig ys b ū ||
      (D.computingB b && ū.all (Term.simpleB (relParams sig ys)))

theorem Decls.flatAtomB_sound {D : Decls} {cons : List Sym} (hc : ∀ g, D.conSig g ≠ none → g ∈ cons) {sig : List (IO × Ty)} {ys : List Var}
    {p : PredSym} {ū : List Term} (h : D.flatAtomB cons sig ys p ū = true) : D.FlatAtom sig ys p ū := by
  cases p with
  | user r => exact Decls.flatCallB_sound h
  | builtin b =>
    simp only [Decls.flatAtomB, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (h | h) | h
    · refine .inl ?_
      unfold Decls.flatTestB at h
      rw [Bool.and_eq_true] at h
      refine ⟨?_, fun u hu => Term.simpleB_sound (List.all_eq_true.mp h.2 u hu)⟩
      have h := h.1
      split at h
      · rename_i sch hs
        exact ⟨sch, hs, fun e he => of_decide_eq_true (List.all_eq_true.mp h e he)⟩
      · cases h
    · exact .inr (.inl (Decls.flatMemberB_sound hc h))
    · exact .inr (.inr ⟨Decls.computingB_iff.mp h.1, fun u hu => Term.simpleB_sound (List.all_eq_true.mp h.2 u hu)⟩)

def Goal.flatBodyB (D : Decls) (cons : List Sym) (sig : List (IO × Ty)) (ys : List Var) : Goal → Bool
  | .nil => true
  | .unify t u G => t.simpleB (relParams sig ys) && u.simpleB (relParams sig ys) && G.flatBodyB D cons sig ys
  | .ex _ _ G => G.flatBodyB D cons sig ys
  | .call q ū G | .neg q ū G => D.flatAtomB cons sig ys q ū && G.flatBodyB D cons sig ys
  | .agg _ d _ q ū G =>
    (match q with | .user r => D.flatCallB (relParams sig ys) r ū | .builtin b => D.flatMemberB cons sig ys b ū) &&
      d.simpleB (relParams sig ys) && G.flatBodyB D cons sig ys

theorem Goal.flatBodyB_sound {D : Decls} {cons : List Sym} (hc : ∀ g, D.conSig g ≠ none → g ∈ cons) {sig : List (IO × Ty)} {ys : List Var} :
    ∀ {G : Goal}, G.flatBodyB D cons sig ys = true → G.FlatBody D sig ys
  | .nil, _ => trivial
  | .unify _ _ G, h => by
    simp only [Goal.flatBodyB, Bool.and_eq_true] at h
    exact ⟨Term.simpleB_sound h.1.1, Term.simpleB_sound h.1.2, Goal.flatBodyB_sound hc (G := G) h.2⟩
  | .ex _ _ G, h => Goal.flatBodyB_sound hc (G := G) h
  | .call _ _ G, h | .neg _ _ G, h => by
    simp only [Goal.flatBodyB, Bool.and_eq_true] at h
    exact ⟨Decls.flatAtomB_sound hc h.1, Goal.flatBodyB_sound hc (G := G) h.2⟩
  | .agg _ _ _ q _ G, h => by
    simp only [Goal.flatBodyB, Bool.and_eq_true] at h
    refine ⟨?_, Term.simpleB_sound h.1.2, Goal.flatBodyB_sound hc (G := G) h.2⟩
    have h := h.1.1
    cases q with
    | user r => exact Decls.flatCallB_sound h
    | builtin b => exact Decls.flatMemberB_sound hc h

def Goal.noValuesB (D : Decls) : Goal → Bool
  | .nil => true
  | .unify _ _ G | .ex _ _ G | .neg _ _ G | .call (.user _) _ G => G.noValuesB D
  | .call (.builtin b) _ G => !D.computingB b && G.noValuesB D
  | .agg _ _ _ _ _ _ => false

theorem Goal.noValuesB_sound {D : Decls} : ∀ {G : Goal}, G.noValuesB D = true → G.NoValues D
  | .nil, _ => trivial
  | .unify _ _ G, h | .ex _ _ G, h | .neg _ _ G, h | .call (.user _) _ G, h => Goal.noValuesB_sound (G := G) h
  | .call (.builtin b) _ G, h => by
    simp only [Goal.noValuesB, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine ⟨fun hb => ?_, Goal.noValuesB_sound (G := G) h.2⟩
    have := h.1
    rw [Decls.computingB_iff.mpr hb] at this
    cases this
  | .agg _ _ _ _ _ _, h => by cases h

/-- The predicates that a goal calls. -/
theorem Goal.calls_refs : ∀ {G : Goal} {q : Sym}, G.Calls q → ∃ r, r ∈ G.refs ∧ r.sym = q
  | .nil, _, h => h.elim
  | .unify _ _ G, _, h | .ex _ _ G, _, h | .call (.builtin _) _ G, _, h | .neg (.builtin _) _ G, _, h | .agg _ _ _ (.builtin _) _ G, _, h =>
    Goal.calls_refs (G := G) h
  | .call (.user p) _ G, q, h | .neg (.user p) _ G, q, h | .agg _ _ _ (.user p) _ G, q, h => by
    rcases h with h | h
    · exact ⟨p, List.mem_cons_self, h⟩
    · obtain ⟨r, hr, e⟩ := Goal.calls_refs (G := G) h
      exact ⟨r, List.mem_cons_of_mem _ hr, e⟩

theorem Goal.allCalls_refs {p : Ref → Prop} : ∀ {G : Goal}, (∀ r, r ∈ G.refs → p r) → G.AllCalls p
  | .nil, _ => trivial
  | .unify _ _ G, h | .ex _ _ G, h | .call (.builtin _) _ G, h => Goal.allCalls_refs (G := G) h
  | .call (.user r) _ G, h => ⟨h r List.mem_cons_self, Goal.allCalls_refs (G := G) (fun r hr => h r (List.mem_cons_of_mem _ hr))⟩
  | .neg _ _ G, h | .agg _ _ _ _ _ G, h => Goal.allCalls_refs (G := G) (fun r hr => h r (List.mem_append_right _ hr))

/-- `O` of a clause head as a list. -/
def qparamOblL : List (IO × Ty) → List Var → List Var
  | (.out, _) :: sig, y :: ys => y :: qparamOblL sig ys
  | (.inp, _) :: sig, _ :: ys => qparamOblL sig ys
  | _, _ => []

theorem qparamObl_list : ∀ {sig : List (IO × Ty)} {ys : List Var} {x : Var}, qparamObl sig ys x → x ∈ qparamOblL sig ys
  | [], _, _, h | (.inp, _) :: _, [], _, h | (.out, _) :: _, [], _, h => by simp [qparamObl] at h
  | (.out, _) :: sig, y :: ys, x, h => by
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (qparamObl_list h)
  | (.inp, _) :: sig, y :: ys, x, h => qparamObl_list (sig := sig) h

def paramOblL : List ParamTy → List Var → List Var
  | .val .out _ :: sig, y :: ys => y :: paramOblL sig ys
  | .val .inp _ :: sig, _ :: ys => paramOblL sig ys
  | .prom _ :: sig, _ :: ys => paramOblL sig ys
  | _, _ => []

theorem paramObl_list : ∀ {sig : List ParamTy} {ys : List Var} {x : Var}, paramObl sig ys x → x ∈ paramOblL sig ys
  | [], _, _, h => by simp [paramObl] at h
  | .val .inp _ :: _, [], _, h | .val .out _ :: _, [], _, h | .prom _ :: _, [], _, h => by simp [paramObl] at h
  | .val .out _ :: sig, y :: ys, x, h => by
    rcases h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (paramObl_list h)
  | .val .inp _ :: sig, y :: ys, x, h => paramObl_list (sig := sig) h
  | .prom _ :: sig, y :: ys, x, h => paramObl_list (sig := sig) h

/-- `Π₀` of a clause head as a list. -/
def paramPromL : List ParamTy → List Var → List (Cap × Ty)
  | .prom τ :: sig, y :: ys => (.pvar y, τ) :: paramPromL sig ys
  | .val _ _ :: sig, _ :: ys => paramPromL sig ys
  | _, _ => []

theorem paramProm_list : ∀ (sig : List ParamTy) (ys : List Var), capsOf (paramPromL sig ys) = paramProm sig ys
  | [], _ => rfl
  | .val _ _ :: _, [] | .prom _ :: _, [] => rfl
  | .prom τ :: sig, y :: ys => by
    show capsOf ((.pvar y, τ) :: paramPromL sig ys) = (paramProm sig ys).ins (.pvar y) τ
    rw [capsOf_cons, paramProm_list sig ys]
  | .val m τ :: sig, y :: ys => by
    show capsOf (paramPromL sig ys) = paramProm sig ys
    exact paramProm_list sig ys

/-! ### The whole program -/

namespace Written

variable (W : Written)

def constNames : List Sym := W.consts.map Prod.fst

/-- The declarations (§1.2, §1.9): what comes from outside has closed types with values and without names; no parameter is used that is not
declared; the prelude is there; and the places tell the constants and constructors of a type apart. -/
def declsB : Bool :=
  let D := W.decls
  W.ext.all (fun e => match e.2 with | .ch τ => τ.params.isEmpty && τ.freeB D W.conNames && τ.inhabB D W.conNames W.constNames 50 | _ => false) &&
  W.cons.all (fun e => match D.dataParams e.2.2 with | some πs => e.2.1.all (fun τ => τ.params.all (fun π => decide (π ∈ πs))) | none => true) &&
  (decide (D.dataParams "std::error" = some []) && decide (D.dataParams "std::outcome" = some []) &&
    decide (D.conSig "std::fail" = some ([], "std::error")) && decide (D.conSig "std::poisoned" = some ([.data "std::error" []], "std::error")) &&
    decide (D.conSig "std::closed" = some ([], "std::error")) && decide (D.conSig "std::dropped" = some ([], "std::error")) &&
    decide (D.conSig "std::aborted" = some ([], "std::error")) && decide (D.conSig "std::done" = some ([], "std::outcome")) &&
    decide (D.conSig "std::failed" = some ([.data "std::error" []], "std::outcome"))) &&
  (decide (D.constOf "nil" = some "list") && (match D.dataParams "list" with
    | some [α] => !α.nf && decide (D.conSig "cons" = some ([.param α, .data "list" [.param α]], "list"))
    | _ => false) && W.cons.all (fun e => decide (e.2.2 ≠ "list") || decide (e.1 = "cons"))) &&
  (W.consts.all (fun a => W.consts.all (fun b => decide (a.2 ≠ b.2) || decide (W.rank a.1 ≠ W.rank b.1) || decide (a.1 = b.1))) &&
    W.cons.all (fun a => W.cons.all (fun b => decide (a.2.2 ≠ b.2.2) || decide (W.rank a.1 ≠ W.rank b.1) || decide (a.1 = b.1))) &&
    W.consts.all (fun a => W.cons.all (fun b => decide (a.2 ≠ b.2.2) || decide (W.rank a.1 ≠ W.rank b.1))))

/-- The clauses of a predicate (§2.4), and that they are stratified (§1.6). -/
def predB (e : Sym × List (List Var × Goal)) : Bool := (W.cls e.1).all (fun c =>
  (match W.decls.predSig e.1 with
    | some sig => decide (c.1.length = sig.length) && decide c.1.Nodup &&
        goalB W.decls W.conNames W.ps NCtx.empty (qparamOblL sig c.1) (qparamCtx sig c.1) c.2
    | none => true) && c.2.stratB W.level (W.level e.1))

/-- The clause of a procedure (§2.5). -/
def procedureB (e : Sym × List ParamTy × List Var × Proc) : Bool :=
  let sig := e.2.1
  let ys := e.2.2.1
  let B := e.2.2.2.mapInst (Inst.leave W.ps)
  decide (ys.length = sig.length) && decide ys.Nodup && B.seqB && B.refs.all (Ref.noMsgB W.ps) &&
    procB W.decls W.conNames W.ps (fun p => decide (p ∈ W.bulk.map Prod.fst)) (paramOblL sig ys) (paramCtx sig ys) W.decls.ext (paramPromL sig ys) B

/-- What the bulk queries ask is flat, with everything that it uses (§3.6); `R` has to hold what is reachable from `root`. -/
def flatB (root : Sym) (R : List Sym) : Bool :=
  let D := W.decls
  let ρ := W.group
  decide (root ∈ R) && R.all (fun q =>
    (match D.predSig q with
    | some sig =>
      sig.all (fun e => e.2.params.isEmpty && (decide (e.1 = .out) || (match e.2 with | .set τ => τ.isRowB D W.conNames | _ => false))) &&
      (W.cls q).all (fun c => c.2.flatBodyB D W.conNames sig c.1)
    | none => false) &&
    (W.cls q).all (fun c => c.2.refs.all (fun r => decide (r.sym ∈ R) && decide (ρ r.sym ≤ ρ q) && W.ps.all (fun π => decide (r.inst π = .param π)))) &&
    ((W.cls q).all (fun c => c.2.refs.all (fun r => decide (ρ r.sym < ρ q))) ||
      R.all (fun q' => decide (ρ q' ≠ ρ q) || (W.cls q').all (fun c => c.2.noValuesB D))))

/-- The initial process (§2.5). -/
def startB : Bool :=
  procB W.decls W.conNames W.ps (fun p => decide (p ∈ W.bulk.map Prod.fst)) [] Ctx.empty W.decls.ext [] W.start &&
    W.start.refs.all (fun q => q.closedB W.ps && q.noMsgB W.ps) && W.start.types.all (fun τ => τ.params.isEmpty)

/-- **Whether the program is well-formed and well-typed.** -/
def checked : Bool := W.declsB && W.clauses.all W.predB && W.procs.all W.procedureB && W.bulk.all (fun e => W.flatB e.1 e.2) && W.startB

section Sound

variable {W : Written}

theorem mem_cls {p : Sym} {c : List Var × Goal} (h : c ∈ W.cls p) : (p, (W.clauses.lookup p).getD []) ∈ W.clauses ∧ refsWithin W.ps c.2.refs := by
  unfold cls at h
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp h
  refine ⟨?_, by rw [Goal.refs_mapInst]; exact refs_leave W.ps⟩
  cases e : W.clauses.lookup p with
  | none => rw [e] at hc₀; cases hc₀
  | some cs => exact lookup_entry e

theorem aggPicks : W.program.AggPicks := by
  intro k S v hk h
  have h : aggOf W.rank k S = some v := h
  have key : ∀ {ws : List Term}, setOf W.rank (S.filterMap List.head?) = some ws → v ∈ ws → ∃ w ws, w :: ws ∈ S ∧ w = v := by
    intro ws hw hv
    obtain ⟨w, hw', e⟩ := List.mem_filterMap.mp (((setOf_iff.mp hw).2 v).mp hv)
    cases w with
    | nil => cases e
    | cons u us => cases e; exact ⟨_, us, hw', rfl⟩
  rcases hk with rfl | rfl
  · obtain ⟨ws, hw, hv⟩ := Option.bind_eq_some_iff.mp h
    exact key hw (List.mem_of_head? hv)
  · obtain ⟨ws, hw, hv⟩ := Option.bind_eq_some_iff.mp h
    exact key hw (List.mem_of_getLast? hv)

theorem flat_sound {root : Sym} {R : List Sym} (h : W.flatB root R = true) : Flat36 W.decls W.cls W.group root := by
  unfold flatB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hroot, h⟩ := h
  have here := fun q hq => List.all_eq_true.mp h q hq
  have hreach : ∀ q, PReach W.cls root q → q ∈ R := by
    intro q hq
    induction hq with
    | refl => exact hroot
    | step _ hc hcall ih =>
      obtain ⟨r, hr, e⟩ := Goal.calls_refs hcall
      have := here _ ih
      simp only [Bool.and_eq_true] at this
      have := List.all_eq_true.mp (List.all_eq_true.mp this.1.2 _ hc) r hr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      rw [← e]; exact this.1.1
  have hsig : ∀ q, PReach W.cls root q → ∃ sig, W.decls.predSig q = some sig ∧
      (∀ e, e ∈ sig → e.2.Closed ∧ (e.1 = .inp → ∃ τ, e.2 = .set τ ∧ τ.IsRow W.decls)) ∧
      ∀ c, c ∈ W.cls q → c.2.FlatBody W.decls sig c.1 := by
    intro q hq
    have := here q (hreach q hq)
    simp only [Bool.and_eq_true] at this
    have := this.1.1
    split at this
    case h_2 => cases this
    rename_i sig hs
    rw [Bool.and_eq_true] at this
    refine ⟨sig, hs, fun e he => ?_, fun c hc => Goal.flatBodyB_sound W.conNames_all (List.all_eq_true.mp this.2 c hc)⟩
    have := List.all_eq_true.mp this.1 e he
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
    refine ⟨List.isEmpty_iff.mp this.1, fun hi => ?_⟩
    have := this.2.resolve_left (by rw [hi]; exact fun h => by cases h)
    split at this
    · rename_i τ e; exact ⟨τ, e, Ty.isRowB_sound W.conNames_all this⟩
    · cases this
  refine ⟨fun q hq => ?_, fun q hq c hc => ?_, fun q sig hq hs c hc => ?_, fun q hq c hc q' hcall => ?_, fun q hq => ?_⟩
  · obtain ⟨sig, hs, h, _⟩ := hsig q hq; exact ⟨sig, hs, h⟩
  · refine Goal.allCalls_refs (fun r hr => ?_)
    have := here q (hreach q hq)
    simp only [Bool.and_eq_true] at this
    have := List.all_eq_true.mp (List.all_eq_true.mp this.1.2 _ hc) r hr
    simp only [Bool.and_eq_true] at this
    funext π
    by_cases hπ : π ∈ W.ps
    · exact of_decide_eq_true (List.all_eq_true.mp this.2 π hπ)
    · unfold cls at hc
      obtain ⟨c₀, _, rfl⟩ := List.mem_map.mp hc
      rw [Goal.refs_mapInst] at hr
      obtain ⟨r₀, _, rfl⟩ := List.mem_map.mp hr
      simp [Ref.mapInst, Inst.leave, hπ, Inst.id]
  · obtain ⟨sig', hs', _, h⟩ := hsig q hq
    rw [hs] at hs'; cases hs'
    exact h c hc
  · obtain ⟨r, hr, e⟩ := Goal.calls_refs hcall
    have := here q (hreach q hq)
    simp only [Bool.and_eq_true] at this
    have := List.all_eq_true.mp (List.all_eq_true.mp this.1.2 _ hc) r hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    rw [← e]; exact this.1.2
  · have := here q (hreach q hq)
    rw [Bool.and_eq_true, Bool.or_eq_true] at this
    rcases this.2 with h | h
    · refine .inl (fun c hc q' hcall => ?_)
      obtain ⟨r, hr, e⟩ := Goal.calls_refs hcall
      rw [← e]
      exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h c hc) r hr)
    · refine .inr (fun q' hq' e c hc => Goal.noValuesB_sound ?_)
      have := List.all_eq_true.mp h q' (hreach q' hq')
      simp only [Bool.or_eq_true, decide_eq_true_eq] at this
      exact List.all_eq_true.mp (this.resolve_left (fun h => h e)) c hc

/-- **If the check says yes, the standing hypotheses of §4 hold.** -/
theorem standing (h : W.checked = true) : W.program.Standing13 W.cls W.level := by
  unfold checked at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hd, hpr⟩, hq⟩, hb⟩, _⟩ := h
  unfold declsB at hd
  simp only [Bool.and_eq_true] at hd
  obtain ⟨⟨⟨⟨hext, hdata⟩, hprel⟩, ⟨⟨hnil, hcons⟩, honly⟩⟩, ⟨⟨hr₁, hr₂⟩, hr₃⟩⟩ := hd
  have hc := W.conNames_all
  have ext : ∀ c σ, W.decls.ext c = some σ → ∃ τ, σ = .ch τ ∧ τ.Closed ∧ τ.NameFree W.decls ∧ τ.Inhab W.decls := by
    intro c σ hcσ
    have := List.all_eq_true.mp hext _ (lookup_entry (l := W.ext) hcσ)
    simp only at this
    split at this
    · rename_i τ
      simp only [Bool.and_eq_true] at this
      exact ⟨τ, rfl, List.isEmpty_iff.mp this.1.1, Ty.freeB_sound hc this.1.2, Ty.inhabB_sound hc _ _ this.2⟩
    · cases this
  have hlist : W.decls.HasList := by
    refine ⟨of_decide_eq_true hnil, ?_, fun g τs hg => ?_⟩
    · split at hcons
      · rename_i α hα
        rw [Bool.and_eq_true] at hcons
        exact ⟨α, by simpa using hcons.1, hα, of_decide_eq_true hcons.2⟩
      · cases hcons
    · have := List.all_eq_true.mp honly _ (lookup_entry (l := W.cons) hg)
      simpa using this
  have hstd : W.program.Standard W.rank := ⟨fun _ _ => Iff.rfl, fun _ => rfl, fun _ _ => Iff.rfl, fun _ _ => rfl, hlist⟩
  obtain ⟨a₁, a₂, a₃, a₄⟩ := hstd.aggregates (fun _ _ => rfl)
  have hrank : W.decls.RankOk W.rank := by
    refine ⟨fun a b δ ha hb e => ?_, fun g g' δ τs τs' hg hg' e => ?_, fun a g δ τs ha hg e => ?_⟩
    · have := List.all_eq_true.mp (List.all_eq_true.mp hr₁ _ (lookup_entry (l := W.consts) ha)) _ (lookup_entry (l := W.consts) hb)
      simpa [e] using this
    · have := List.all_eq_true.mp (List.all_eq_true.mp hr₂ _ (lookup_entry (l := W.cons) hg)) _ (lookup_entry (l := W.cons) hg')
      simpa [e] using this
    · have := List.all_eq_true.mp (List.all_eq_true.mp hr₃ _ (lookup_entry (l := W.consts) ha)) _ (lookup_entry (l := W.cons) hg)
      simp [e] at this
  have flat : ∀ p, W.decls.gpuEligible p → ∃ ρ, Flat36 W.decls W.cls ρ p := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
    exact ⟨W.group, flat_sound (List.all_eq_true.mp hb e he)⟩
  have proc : ∀ q ys B, W.decls.procClause q = some (ys, B) → ∃ sig, W.decls.procSig q = some sig ∧ ProcClauseOk W.decls sig ys B ∧ B.ValInst := by
    intro q ys B hB
    obtain ⟨⟨sig, ys', B'⟩, hl, e⟩ := Option.map_eq_some_iff.mp hB
    cases e
    have := List.all_eq_true.mp hq _ (lookup_entry (l := W.procs) hl)
    unfold procedureB at this
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := this
    have hw : refsWithin W.ps (B'.mapInst (Inst.leave W.ps)).refs := by rw [Proc.refs_mapInst]; exact refs_leave W.ps
    have ht := procB_sound (O' := paramObl sig ys') hc (fun p hp => of_decide_eq_true (p := p ∈ W.bulk.map Prod.fst) hp) (fun x hx => paramObl_list hx) _ hw h₅
    rw [paramProm_list] at ht
    exact ⟨sig, by show (W.procs.lookup q).map Prod.fst = _; rw [hl]; rfl, ⟨h₁, h₂, Proc.seqB_sound h₃, ht⟩,
      fun r hr => Ref.noMsgB_sound (hw r (Proc.qrefs_sub hr)) (List.all_eq_true.mp h₄ r (Proc.qrefs_sub hr))⟩
  exact
    { extCh := fun c σ h => (ext c σ h).imp (fun _ h => h.1)
      extFin := ⟨W.ext.map Prod.fst, fun c hcn => by
        cases e : W.decls.ext c with
        | none => exact (hcn e).elim
        | some x => exact List.mem_map_of_mem (lookup_entry (l := W.ext) e)⟩
      extClosed := fun c τ h => by obtain ⟨_, rfl, h, _⟩ := ext c τ h; exact h
      external := fun c τ h => by obtain ⟨_, e, _, h⟩ := ext c _ h; cases e; exact h
      dataWF := fun g τs δ πs hg hπ τ hτ π hπ' => by
        have := List.all_eq_true.mp hdata _ (lookup_entry (l := W.cons) hg)
        simp only at this
        rw [show W.decls.dataParams δ = some πs from hπ] at this
        exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp this τ hτ) π hπ')
      prelude := by
        simp only [decide_eq_true_eq] at hprel
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨p₁, p₂⟩, p₃⟩, p₄⟩, p₅⟩, p₆⟩, p₇⟩, p₈⟩, p₉⟩ := hprel
        exact ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉⟩
      defined := fun q sig h => by
        obtain ⟨x, hx, _⟩ := Option.map_eq_some_iff.mp h
        exact ⟨x.2.1, x.2.2.mapInst (Inst.leave W.ps), by show (W.procs.lookup q).map _ = _; rw [hx]; rfl⟩
      finite := ⟨W.clauses.map Prod.fst, fun q hq => by
        cases e : W.cls q with
        | nil => exact (hq e).elim
        | cons c cs => exact List.mem_map_of_mem (mem_cls (c := c) (by rw [e]; exact List.mem_cons_self)).1⟩
      clauses := ⟨fun p sig hs c hcm => by
        obtain ⟨hm, hw⟩ := mem_cls hcm
        have := List.all_eq_true.mp (List.all_eq_true.mp hpr _ hm) c hcm
        simp only [Bool.and_eq_true] at this
        have := this.1
        rw [show W.decls.predSig p = some sig from hs] at this
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        exact ⟨this.1.1, this.1.2, goalB_sound hc c.2 (fun x hx => qparamObl_list hx) hw this.2⟩,
        fun q ys B h => by obtain ⟨sig, h₁, h₂, _⟩ := proc q ys B h; exact ⟨sig, h₁, h₂⟩⟩
      instances := fun q ys B h => by obtain ⟨_, _, _, h⟩ := proc q ys B h; exact h
      strat := fun q c hcm => by
        have := List.all_eq_true.mp (List.all_eq_true.mp hpr _ (mem_cls hcm).1) c hcm
        simp only [Bool.and_eq_true] at this
        exact Goal.stratB_sound this.2
      flat := fun p hp => (flat p hp).imp (fun _ h => h.flatFor)
      preds := fun _ _ => Iff.rfl
      procs := fun _ _ _ => Iff.rfl
      order := orderOk_of_prec hrank (fun _ _ => Iff.rfl)
      builtins := a₁
      interp := a₂
      aggregates := a₄
      eligible := flat
      aggSet := a₃
      aggPicks := aggPicks }

/-- **And the initial process is well-typed**, with closed types and instances. -/
theorem start_ok (h : W.checked = true) :
    Typed W.decls VSet.empty Ctx.empty W.decls.ext PCtx.empty W.start ∧ W.start.TClosed ∧ W.start.ValInst := by
  unfold checked startB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨_, ⟨h₁, h₂⟩, h₃⟩ := h
  have hon : refsOn W.ps W.start.refs := by unfold start; rw [Proc.refs_mapInst]; exact refs_close W.ps
  have here := fun q hq => List.all_eq_true.mp h₂ q hq
  simp only [Bool.and_eq_true] at here
  refine ⟨procB_sound (O' := VSet.empty) W.conNames_all (fun p hp => of_decide_eq_true (p := p ∈ W.bulk.map Prod.fst) hp) (fun x hx => hx.elim) _ hon.within h₁, ?_, ?_⟩
  · exact Proc.tclosed_of (fun q hq => Ref.closedB_sound (hon q hq) (here q hq).1) (fun τ hτ => List.isEmpty_iff.mp (List.all_eq_true.mp h₃ τ hτ))
  · exact fun q hq => Ref.noMsgB_sound (hon.within q (Proc.qrefs_sub hq)) (here q (Proc.qrefs_sub hq)).2

theorem instOn : W.program.InstOn W.cls W.ps :=
  ⟨fun _ _ hc => (mem_cls hc).2, fun q ys B h => by
    obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp h
    cases e
    rw [Proc.refs_mapInst]; exact refs_leave W.ps⟩

theorem start_on : refsOn W.ps W.start.refs := by unfold start; rw [Proc.refs_mapInst]; exact refs_close W.ps

theorem ext_all (n : Name) (h : W.program.D.ext n ≠ none) : n ∈ W.ext.map Prod.fst := by
  cases e : W.decls.ext n with
  | none => exact (h e).elim
  | some x => exact List.mem_map_of_mem (lookup_entry (l := W.ext) e)

end Sound

/-! ### The theorems without assumptions on the program -/

/-- What the functions are given that run the program. -/
def setting (fuel depth low : Nat) : Setting :=
  standard W.program W.conNames W.rank W.cls fuel depth (okValue W.decls W.conNames) W.level low

/-- The program of the specification (§3). -/
noncomputable def spec : Program := W.program.spec W.cls W.level

variable {W}

/-- **A trace that the checker of runs accepts is one that the specification allows**, for a program that `checked` says yes to. -/
theorem trace_checked (h : W.checked = true) {fuel depth low : Nat} {chs : List Choice} {trace : List Label13} {e : End}
    (ht : checkTrace W.program (W.setting fuel depth low) W.start chs trace e = true) : IsTrace W.spec W.start trace e :=
  have ⟨a, b, c⟩ := start_ok h
  StreamLog.trace_checked (standing h) (fun _ _ => Iff.rfl) W.conNames_all (okValue_ok W.program W.conNames_all) a b c ht

/-- **The traces that `tracesF` names are all traces that the specification allows**, of those whose inputs are the first ones of `w`, for a
program that `checked` says yes to. -/
theorem traces_exact (h : W.checked = true) {w : List (Name × Term)} {fuel depth low : Nat} {A : Atlas} {Ts : List (List Label13 × End)}
    (ht : tracesF W.program (W.setting fuel depth low) true W.start w W.ps (W.ext.map Prod.fst) A = some Ts) (T : List Label13) (e : End) :
    (T, e) ∈ Ts ↔ IsTrace W.spec W.start T e ∧ inputs T <+: w :=
  have ⟨a, b, c⟩ := start_ok h
  StreamLog.traces_exact (standing h) (.of_aggOf (rank := W.rank) (fun _ _ => rfl)) (fun _ _ => Iff.rfl) W.conNames_all
    (okValue_ok W.program W.conNames_all) a b c instOn start_on ext_all ht T e

/-- The same for the line protocol. -/
theorem fed_exact (h : W.checked = true) {w : List (Name × Term)} {fuel depth low : Nat} {A : Atlas} {Ts : List (List Label13 × End)}
    (ht : tracesF W.program (W.setting fuel depth low) false W.start w W.ps (W.ext.map Prod.fst) A = some Ts) (T : List Label13) (e : End) :
    (T, e) ∈ Ts ↔ IsFedTrace W.spec W.start false w T e :=
  have ⟨a, b, c⟩ := start_ok h
  StreamLog.fed_exact (standing h) (.of_aggOf (rank := W.rank) (fun _ _ => rfl)) (fun _ _ => Iff.rfl) W.conNames_all
    (okValue_ok W.program W.conNames_all) a b c instOn start_on ext_all ht T e

end Written

end StreamLog
