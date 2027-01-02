/-
StreamLog v0.13.16, §2: **a type checker that is proven right.**

`goalB` and `procB` go through a goal or a process and apply the rules of §2.2 to §2.5. If they say yes, there is a derivation (`goalB_sound`,
`procB_sound`). They may say no to a program that is well-typed: where a rule asks for a type that stands nowhere, such as that of both sides
of an equation, they try the types that the terms themselves suggest (`inferT`), and about that nothing is proven, since every suggestion is
checked.
-/
import StreamLog.ValueType
import StreamLog.Alike13
import StreamLog.ProcVariants

namespace StreamLog

/-! ### Instances -/

/-- The parameters for name-free types get name-free types. -/
def instFreeB (D : Decls) (cons : List Sym) : List TParam → List Ty → Bool
  | π :: πs, τ :: τs => (!π.nf || τ.freeB D cons) && instFreeB D cons πs τs
  | _, _ => true

theorem instFreeB_sound {D : Decls} {cons : List Sym} (hc : ∀ g, D.conSig g ≠ none → g ∈ cons) : ∀ {πs : List TParam} {τs : List Ty},
    instFreeB D cons πs τs = true → InstSubst D (instOf πs τs)
  | [], _, _ => fun π h => Ty.NameFree.param D h
  | _ :: _, [], _ => fun π h => Ty.NameFree.param D h
  | π' :: πs, τ :: τs, h => fun π hπ => by
    unfold instFreeB at h
    rw [Bool.and_eq_true] at h
    unfold instOf
    split
    · rename_i e
      have h := h.1
      rw [← e, hπ] at h
      exact Ty.freeB_sound hc (by simpa using h)
    · exact instFreeB_sound hc h.2 π hπ

/-- The same for an instance that changes only the parameters `ps`. -/
def instOkB (D : Decls) (cons : List Sym) (ps : List TParam) (σ : Inst) : Bool := ps.all (fun π => !π.nf || (σ π).freeB D cons)

theorem instOkB_sound {D : Decls} {cons : List Sym} (hc : ∀ g, D.conSig g ≠ none → g ∈ cons) {ps : List TParam} {σ : Inst} (hσ : σ.Within ps)
    (h : instOkB D cons ps σ = true) : InstSubst D σ := by
  intro π hπ
  by_cases hm : π ∈ ps
  · have := List.all_eq_true.mp h π hm
    rw [hπ] at this
    exact Ty.freeB_sound hc (by simpa using this)
  · rcases hσ π hm with e | e
    · rw [e]; exact Ty.NameFree.param D hπ
    · rw [e]; exact fun h => by cases h

/-! ### Terms -/

def constTyB (D : Decls) (cons : List Sym) : Const → Ty → Bool
  | .int _, .base .int | .int _, .base .rat | .str _, .base .string => true
  | .rat q, .base .rat => decide (q.den ≠ 1)
  | .sym a, .data δ targs => decide (D.constOf a = some δ) &&
      (match D.dataParams δ with
      | some πs => decide (targs.length = πs.length) && instFreeB D cons πs targs
      | none => false)
  | _, _ => false

mutual

/-- `Γ;Δ ⊢ t : τ` (§2.2). -/
def hasTyB (D : Decls) (cons : List Sym) (Δ : NCtx) : Ctx → Term → Ty → Bool
  | Γ, .var x, τ => (match Γ x with | some (σ, _) => decide (σ = τ) | none => false)
  | _, .const c, τ => constTyB D cons c τ
  | Γ, .con g args, .data δ targs =>
    (match D.conSig g, D.dataParams δ with
    | some (τs, δ'), some πs => decide (δ' = δ ∧ targs.length = πs.length ∧ args.length = τs.length) && instFreeB D cons πs targs &&
        hasTyL D cons Δ Γ args (τs.map (Ty.isubst (instOf πs targs)))
    | _, _ => false)
  | _, .name n, .ch τ => decide (Δ n = some (.ch τ))
  | _, .name n, .fut τ => decide (Δ n = some (.fut τ))
  | _, .name n, .snd τ => decide (Δ n = some (.snd τ))
  | _, .name n, .rcv τ => decide (Δ n = some (.rcv τ))
  | _, .setv vs, .set τ => τ.freeB D cons && hasTyA D cons Δ Ctx.empty vs τ
  | _, _, _ => false

def hasTyL (D : Decls) (cons : List Sym) (Δ : NCtx) : Ctx → List Term → List Ty → Bool
  | Γ, t :: ts, τ :: τs => hasTyB D cons Δ Γ t τ && hasTyL D cons Δ Γ ts τs
  | _, _, _ => true

def hasTyA (D : Decls) (cons : List Sym) (Δ : NCtx) : Ctx → List Term → Ty → Bool
  | _, [], _ => true
  | Γ, t :: ts, τ => hasTyB D cons Δ Γ t τ && hasTyA D cons Δ Γ ts τ

end

section Terms

variable {D : Decls} {cons : List Sym} {Δ : NCtx}

theorem constTyB_sound (hc : ∀ g, D.conSig g ≠ none → g ∈ cons) {c : Const} {τ : Ty} (h : constTyB D cons c τ = true) : D.ConstTy c τ := by
  unfold constTyB at h
  split at h
  · exact .int
  · exact .intRat
  · exact .str
  · exact .rat (by simpa using h)
  · rw [Bool.and_eq_true] at h
    obtain ⟨h₁, h₂⟩ := h
    split at h₂
    · rename_i πs hπ
      rw [Bool.and_eq_true] at h₂
      exact .sym (by simpa using h₁) hπ (by simpa using h₂.1) (instFreeB_sound hc h₂.2)
    · cases h₂
  · cases h

mutual

theorem hasTyB_sound (hc : ∀ g, D.conSig g ≠ none → g ∈ cons) : ∀ (Γ : Ctx) (t : Term) (τ : Ty), hasTyB D cons Δ Γ t τ = true → HasTy D Δ Γ t τ
  | Γ, .var x, τ, h => by
    unfold hasTyB at h
    split at h
    · rename_i σ m e
      have h : σ = τ := by simpa using h
      subst h; exact .var e
    · cases h
  | Γ, .const c, τ, h => by
    unfold hasTyB at h
    exact .const (constTyB_sound hc h)
  | Γ, .con g args, τ, h => by
    cases τ with
    | data δ targs =>
      unfold hasTyB at h
      split at h
      · rename_i τs δ' πs hg hπ
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨rfl, h₂, h₃⟩, h₄⟩, h₅⟩ := h
        exact .con ⟨τs, πs, hg, hπ, h₂, instFreeB_sound hc h₄, rfl⟩ (by rw [List.length_map]; exact h₃) (hasTyL_sound hc Γ args _ h₅)
      · cases h
    | _ => simp [hasTyB] at h
  | Γ, .name n, τ, h => by
    cases τ with
    | ch => exact .chan (by simpa [hasTyB] using h)
    | fut => exact .fut (by simpa [hasTyB] using h)
    | snd => exact .sndEnd (by simpa [hasTyB] using h)
    | rcv => exact .rcvEnd (by simpa [hasTyB] using h)
    | _ => simp [hasTyB] at h
  | Γ, .setv vs, τ, h => by
    cases τ with
    | set τ =>
      unfold hasTyB at h
      rw [Bool.and_eq_true] at h
      exact .set (hasTyA_sound hc Ctx.empty vs τ h.2) (Ty.freeB_sound hc h.1)
    | _ => simp [hasTyB] at h

theorem hasTyL_sound (hc : ∀ g, D.conSig g ≠ none → g ∈ cons) : ∀ (Γ : Ctx) (ts : List Term) (τs : List Ty), hasTyL D cons Δ Γ ts τs = true →
    ∀ p, p ∈ ts.zip τs → HasTy D Δ Γ p.1 p.2
  | _, [], _, _, p, hp => by simp at hp
  | _, _ :: _, [], _, p, hp => by simp at hp
  | Γ, t :: ts, τ :: τs, h, p, hp => by
    unfold hasTyL at h
    rw [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hasTyB_sound hc Γ t τ h.1
    · exact hasTyL_sound hc Γ ts τs h.2 p hp

theorem hasTyA_sound (hc : ∀ g, D.conSig g ≠ none → g ∈ cons) : ∀ (Γ : Ctx) (ts : List Term) (τ : Ty), hasTyA D cons Δ Γ ts τ = true →
    ∀ v, v ∈ ts → HasTy D Δ Γ v τ
  | _, [], _, _, v, hv => by cases hv
  | Γ, t :: ts, τ, h, v, hv => by
    unfold hasTyA at h
    rw [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hv with e | hv
    · rw [e]; exact hasTyB_sound hc Γ t τ h.1
    · exact hasTyA_sound hc Γ ts τ h.2 v hv

end

theorem grB_iff {Γ : Ctx} {t : Term} : Γ.grB t = true ↔ Γ.gr t := by unfold Ctx.grB Ctx.gr; rw [List.all_eq_true]

end Terms

/-! ### Suggestions

Nothing is proven about these, and nothing has to be. -/

mutual

/-- What the parameters in a type have to stand for, so that it becomes the other one. -/
def Ty.against : Ty → Ty → List (TParam × Ty)
  | .param π, τ => [(π, τ)]
  | .data _ as, .data _ bs => Ty.againstL as bs
  | .ch a, .ch b | .fut a, .fut b | .set a, .set b | .snd a, .snd b | .rcv a, .rcv b => Ty.against a b
  | .msg a as, .msg b bs => Ty.against a b ++ Ty.againstL as bs
  | _, _ => []

def Ty.againstL : List Ty → List Ty → List (TParam × Ty)
  | a :: as, b :: bs => Ty.against a b ++ Ty.againstL as bs
  | _, _ => []

end

mutual

/-- One type from two suggestions: an integer may be a rational, too. -/
def Ty.join : Ty → Ty → Ty
  | .base .int, .base .rat => .base .rat
  | .data δ as, .data _ bs => .data δ (Ty.joinL as bs)
  | .set a, .set b => .set (Ty.join a b)
  | a, _ => a

def Ty.joinL : List Ty → List Ty → List Ty
  | a :: as, b :: bs => Ty.join a b :: Ty.joinL as bs
  | as, _ => as

end

mutual

/-- No integer stands in the term, and no empty set, so what it suggests is no guess. -/
def Term.sure : Term → Bool
  | .const (.int _) => false
  | .con _ ts => Term.sureL ts
  | .setv vs => !vs.isEmpty && Term.sureL vs
  | _ => true

def Term.sureL : List Term → Bool
  | [] => true
  | t :: ts => Term.sure t && Term.sureL ts

end

/-- The suggestions for one parameter as one. -/
def joined (π : TParam) (l : List (TParam × Ty)) : Option Ty :=
  ((l.filter (fun e => decide (e.1 = π))).map Prod.snd).foldl (fun o τ => match o with | some σ => some (σ.join τ) | none => some τ) none

/-- What the arguments say of a parameter in the types `τs`: those that are sure, if there are such. -/
def suggested (ts : List (Term × Option Ty)) (τs : List Ty) (π : TParam) : Option Ty :=
  let all := ts.zip τs
  let of_ (l : List ((Term × Option Ty) × Ty)) := l.flatMap (fun e => match e.1.2 with | some σ => e.2.against σ | none => [])
  joined π (of_ (all.filter (fun e => e.1.1.sure))) <|> joined π (of_ all)

mutual

/-- A type that the term may have. Where nothing says what a type parameter stands for, as in `{}`, it is `other`, if there is one. -/
def inferT (D : Decls) (Δ : NCtx) (Γ : Ctx) (other : Option Ty) : Term → Option Ty
  | .var x => (Γ x).map Prod.fst
  | .name n => Δ n
  | .const (.int _) => some (.base .int)
  | .const (.rat _) => some (.base .rat)
  | .const (.str _) => some (.base .string)
  | .const (.sym a) => do
    let δ ← D.constOf a
    return .data δ (← (← D.dataParams δ).mapM (fun _ => other))
  | .con g args => do
    let (τs, δ) ← D.conSig g
    let ts := inferL D Δ Γ other args
    return .data δ (← (← D.dataParams δ).mapM (fun π => suggested ts τs π <|> other))
  | .setv vs => (((inferL D Δ Γ other vs).filterMap Prod.snd).foldl (fun o τ => match o with | some σ => some (Ty.join σ τ) | none => some τ) none <|> other).map .set

def inferL (D : Decls) (Δ : NCtx) (Γ : Ctx) (other : Option Ty) : List Term → List (Term × Option Ty)
  | [] => []
  | t :: ts => (t, inferT D Δ Γ other t) :: inferL D Δ Γ other ts

end

/-- The types that the terms suggest, the sure ones first. -/
def inferAll (D : Decls) (Δ : NCtx) (Γ : Ctx) (ts : List Term) : List Ty :=
  let both (o : Option Ty) := match ts.filterMap (inferT D Δ Γ o) with
    | [σ, τ] => [σ, τ, σ.join τ]
    | l => l
  both none ++ both (some (.base .int))

/-! ### Queries -/

def qargsB (D : Decls) (cons : List Sym) (Δ : NCtx) (Γ : Ctx) : List (IO × Ty) → List Term → Bool
  | [], [] => true
  | (m, τ) :: sig, u :: ū => hasTyB D cons Δ Γ u τ && (decide (m = .out) || Γ.grB u) && qargsB D cons Δ Γ sig ū
  | _, _ => false

/-- The parameters of a schema, and the types that the arguments suggest for them. -/
def suggestedInst (D : Decls) (Δ : NCtx) (Γ : Ctx) (sch : Schema) (ū : List Term) : List TParam × List Ty :=
  let πs := (sch.flatMap (fun e => e.2.params)).eraseDups
  let τs := sch.map Prod.snd
  (πs, πs.map (fun π => (suggested (inferL D Δ Γ none ū) τs π <|> suggested (inferL D Δ Γ (some (.base .int)) ū) τs π).getD (.param π)))

/-- The signature of `p` at this call: at the instance that stands at it, and for a built-in at the one that the arguments suggest. -/
def sigB (D : Decls) (cons : List Sym) (ps : List TParam) (Δ : NCtx) (Γ : Ctx) (p : PredSym) (ū : List Term) : Option (List (IO × Ty)) :=
  match p with
  | .user p => (D.predSig p.sym).bind (fun sig => if instOkB D cons ps p.inst then some (Schema.inst sig p.inst) else none)
  | .builtin b => (D.builtinSig b).bind (fun sch =>
      let i := suggestedInst D Δ Γ sch ū
      if instFreeB D cons i.1 i.2 then some (sch.inst (instOf i.1 i.2)) else none)

/-- `Γ;Δ ⊢q p(ū) ⇒ Γ₁` (§2.3). -/
def queryB (D : Decls) (cons : List Sym) (ps : List TParam) (Δ : NCtx) (Γ : Ctx) (p : PredSym) (ū : List Term) : Option Ctx :=
  match sigB D cons ps Δ Γ p ū with
  | some sig => if qargsB D cons Δ Γ sig ū then some (Γ.mark (Term.varsL (qOuts sig ū))) else none
  | none => none

section Queries

variable {D : Decls} {cons : List Sym} {ps : List TParam} {Δ : NCtx}

theorem qargsB_sound (hc : ∀ g, D.conSig g ≠ none → g ∈ cons) {Γ : Ctx} : ∀ {sig : List (IO × Ty)} {ū : List Term},
    qargsB D cons Δ Γ sig ū = true → QArgs D Δ Γ sig ū
  | [], [], _ => .nil
  | [], _ :: _, h => by simp [qargsB] at h
  | _ :: _, [], h => by simp [qargsB] at h
  | (m, τ) :: sig, u :: ū, h => by
    unfold qargsB at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
    refine .cons (hasTyB_sound hc _ _ _ h₁) (fun hm => ?_) (qargsB_sound hc h₃)
    rcases h₂ with h₂ | h₂
    · rw [hm] at h₂; cases h₂
    · exact grB_iff.mp h₂

theorem queryB_sound (hc : ∀ g, D.conSig g ≠ none → g ∈ cons) {Γ Γ₁ : Ctx} {p : PredSym} {ū : List Term} (hp : refsWithin ps p.refs)
    (h : queryB D cons ps Δ Γ p ū = some Γ₁) : Query D Δ Γ p ū Γ₁ := by
  unfold queryB at h
  split at h
  case h_2 => cases h
  rename_i sig hsig
  split at h
  case isFalse => cases h
  rename_i ha
  cases h
  refine ⟨sig, ?_, qargsB_sound hc ha, rfl⟩
  cases p with
  | user p =>
    obtain ⟨sig₀, h₀, h₁⟩ := Option.bind_eq_some_iff.mp hsig
    split at h₁
    · rename_i hi
      cases h₁
      exact ⟨sig₀, h₀, instOkB_sound hc (hp p List.mem_cons_self) hi, rfl⟩
    · cases h₁
  | builtin b =>
    obtain ⟨sch, h₀, h₁⟩ := Option.bind_eq_some_iff.mp hsig
    simp only at h₁
    split at h₁
    · rename_i hi
      cases h₁
      exact ⟨sch, h₀, _, instFreeB_sound hc hi, rfl⟩
    · cases h₁

end Queries

/-! ### Goals -/

/-- A type that both terms have, of those that they suggest. -/
def sameTyB (D : Decls) (cons : List Sym) (Δ : NCtx) (Γ : Ctx) (t u : Term) : Option Ty :=
  (inferAll D Δ Γ [t, u]).findSome? (fun τ => if hasTyB D cons Δ Γ t τ && hasTyB D cons Δ Γ u τ then some τ else none)

theorem sameTyB_sound {D : Decls} {cons : List Sym} {Δ : NCtx} (hc : ∀ g, D.conSig g ≠ none → g ∈ cons) {Γ : Ctx} {t u : Term} {τ : Ty}
    (h : sameTyB D cons Δ Γ t u = some τ) : HasTy D Δ Γ t τ ∧ HasTy D Δ Γ u τ := by
  unfold sameTyB at h
  obtain ⟨o, _, h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  · rename_i h'
    cases h
    rw [Bool.and_eq_true] at h'
    exact ⟨hasTyB_sound hc _ _ _ h'.1, hasTyB_sound hc _ _ _ h'.2⟩
  · cases h

/-- `res(agg, τ̄)` (§2.4). -/
def aggResB (D : Decls) (cons : List Sym) : AggKind → List Ty → Option Ty
  | .count, _ => some (.base .int)
  | .sum, .base .int :: _ => some (.base .int)
  | .sum, .base .rat :: _ => some (.base .rat)
  | .min, τ :: _ | .max, τ :: _ => if τ.freeB D cons then some τ else none
  | _, _ => none

theorem aggResB_sound {D : Decls} {cons : List Sym} (hc : ∀ g, D.conSig g ≠ none → g ∈ cons) {k : AggKind} {τs : List Ty} {τ : Ty}
    (h : aggResB D cons k τs = some τ) : AggRes D k τs τ := by
  unfold aggResB at h
  split at h
  · cases h; exact .count
  · cases h; exact .sumInt
  · cases h; exact .sumRat
  · split at h
    · rename_i hf; cases h; exact .min (Ty.freeB_sound hc hf)
    · cases h
  · split at h
    · rename_i hf; cases h; exact .max (Ty.freeB_sound hc hf)
    · cases h
  · cases h

/-- `O;Γ;Δ ⊢ₚ G` (§2.4). -/
def goalB (D : Decls) (cons : List Sym) (ps : List TParam) (Δ : NCtx) : List Var → Ctx → Goal → Bool
  | O, Γ, .nil => O.all Γ.isG
  | O, Γ, .unify t u G => (sameTyB D cons Δ Γ t u).isSome && goalB D cons ps Δ O (Γ.markEq t u) G
  | O, Γ, .call p ū G => (match queryB D cons ps Δ Γ p ū with | some Γ₁ => goalB D cons ps Δ O Γ₁ G | none => false)
  | O, Γ, .ex x τ G => (Γ x).isNone && goalB D cons ps Δ (x :: O) (Γ.ext x τ .u) G
  | O, Γ, .neg p ū G => (queryB D cons ps Δ Γ p ū).isSome && ū.all Γ.grB && goalB D cons ps Δ O Γ G
  | O, Γ, .agg k d zs p ū G =>
    zs.all (fun z => (Γ z.1).isNone) && decide (zs.map Prod.fst).Nodup &&
      (match queryB D cons ps Δ (Γ.extL zs) p ū with | some Γ₁ => zs.all (fun z => Γ₁.isG z.1) | none => false) &&
      (Term.varsL ū).all (fun x => decide (x ∈ zs.map Prod.fst) || Γ.isG x) &&
      (match aggResB D cons k (zs.map Prod.snd) with | some τ => hasTyB D cons Δ Γ d τ | none => false) &&
      goalB D cons ps Δ O (Γ.mark d.vars) G

theorem goalB_sound {D : Decls} {cons : List Sym} {ps : List TParam} {Δ : NCtx} (hc : ∀ g, D.conSig g ≠ none → g ∈ cons) :
    ∀ (G : Goal) {O : List Var} {O' : VSet} {Γ : Ctx}, (∀ x, O' x → x ∈ O) → refsWithin ps G.refs → goalB D cons ps Δ O Γ G = true →
      PTyped D Δ O' Γ G
  | .nil, O, O', Γ, hO, _, h => .nil (fun x hx => List.all_eq_true.mp h x (hO x hx))
  | .unify t u G, O, O', Γ, hO, hr, h => by
    unfold goalB at h
    rw [Bool.and_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨⟨τ, h₁⟩, h₂⟩ := h
    obtain ⟨a, b⟩ := sameTyB_sound hc h₁
    exact .unify a b (goalB_sound hc G hO hr h₂)
  | .call p ū G, O, O', Γ, hO, hr, h => by
    unfold goalB at h
    split at h
    · rename_i Γ₁ hq
      exact .call (queryB_sound hc (refsWithin.left hr) hq) (goalB_sound hc G hO (refsWithin.right hr) h)
    · cases h
  | .ex x τ G, O, O', Γ, hO, hr, h => by
    unfold goalB at h
    rw [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    exact .ex h.1 (goalB_sound hc G (fun y hy => hy.elim (fun hy => List.mem_cons_of_mem _ (hO y hy)) (fun e => by rw [e]; exact List.mem_cons_self))
      hr h.2)
  | .neg p ū G, O, O', Γ, hO, hr, h => by
    unfold goalB at h
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨⟨⟨Γ₁, hq⟩, hg⟩, h₂⟩ := h
    exact .neg (queryB_sound hc (refsWithin.left hr) hq) (fun u hu => grB_iff.mp (List.all_eq_true.mp hg u hu)) (goalB_sound hc G hO (refsWithin.right hr) h₂)
  | .agg k d zs p ū G, O, O', Γ, hO, hr, h => by
    unfold goalB at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩ := h
    split at h₃
    case h_2 => cases h₃
    rename_i Γ₁ hq
    split at h₅
    case h_2 => cases h₅
    rename_i τ hτ
    refine .agg (fun z hz => Option.isNone_iff_eq_none.mp (List.all_eq_true.mp h₁ z hz)) h₂ (queryB_sound hc (refsWithin.left hr) hq)
      (fun x hx hn => ?_) (fun z hz => List.all_eq_true.mp h₃ z hz) (aggResB_sound hc hτ) (hasTyB_sound hc _ _ _ h₅)
      (goalB_sound hc G hO (refsWithin.right hr) h₆)
    have := List.all_eq_true.mp h₄ x hx
    rw [Bool.or_eq_true, decide_eq_true_eq] at this
    exact this.resolve_left hn

/-! ### Processes -/

/-- The write capabilities as a list. -/
def capsOf (L : List (Cap × Ty)) : PCtx := fun w => L.lookup w

theorem capsOf_cons (w : Cap) (τ : Ty) (L : List (Cap × Ty)) : capsOf ((w, τ) :: L) = (capsOf L).ins w τ := by
  funext v
  unfold capsOf PCtx.ins
  rw [List.lookup_cons]
  by_cases h : v = w
  · subst h; simp
  · rw [show (v == w) = false from beq_eq_false_iff_ne.mpr h]; simp [h]

theorem capsOf_append : ∀ (l L : List (Cap × Ty)), capsOf (l ++ L) = (capsOf L).insL l
  | [], _ => rfl
  | (w, τ) :: l, L => by rw [List.cons_append, capsOf_cons, capsOf_append l L]; rfl

theorem capsOf_filter (f : Cap → Bool) : ∀ (L : List (Cap × Ty)) (w : Cap),
    capsOf (L.filter (fun e => f e.1)) w = if f w then capsOf L w else none
  | [], w => by simp [capsOf]
  | (v, τ) :: L, w => by
    have ih := capsOf_filter f L w
    rw [List.filter_cons]
    by_cases hv : f v = true
    · simp only [hv, ite_true]
      rw [capsOf_cons, capsOf_cons]
      unfold PCtx.ins
      by_cases h : w = v
      · subst h; simp [hv]
      · simp only [h, ite_false]; exact ih
    · rw [ite_eq_right hv, capsOf_cons]
      unfold PCtx.ins
      by_cases h : w = v
      · subst h; rw [ih, ite_eq_right hv, ite_eq_right hv]
      · simp only [h, ite_false]; exact ih

def dropCaps (ws : List Cap) (L : List (Cap × Ty)) : List (Cap × Ty) := L.filter (fun e => decide (e.1 ∉ ws))

theorem capsOf_dropCaps (ws : List Cap) (L : List (Cap × Ty)) : capsOf (dropCaps ws L) = (capsOf L).eraseL ws := by
  funext w
  unfold dropCaps
  rw [capsOf_filter (fun w => decide (w ∉ ws))]
  unfold PCtx.eraseL
  by_cases h : w ∈ ws <;> simp [h]

theorem capsOf_dropCap (w : Cap) (L : List (Cap × Ty)) : capsOf (dropCaps [w] L) = (capsOf L).erase w := by
  rw [capsOf_dropCaps]
  funext v
  unfold PCtx.eraseL PCtx.erase
  by_cases h : v = w <;> simp [h]

def pargsB (D : Decls) (cons : List Sym) (Δ : NCtx) (Γ : Ctx) : List ParamTy → List Actual → Bool
  | [], [] => true
  | .val m τ :: sig, .tm t :: es => hasTyB D cons Δ Γ t τ && (decide (m = .out) || Γ.grB t) && pargsB D cons Δ Γ sig es
  | .prom _ :: sig, .cap _ :: es => pargsB D cons Δ Γ sig es
  | _, _ => false

theorem pargsB_sound {D : Decls} {cons : List Sym} {Δ : NCtx} (hc : ∀ g, D.conSig g ≠ none → g ∈ cons) {Γ : Ctx} :
    ∀ {sig : List ParamTy} {es : List Actual}, pargsB D cons Δ Γ sig es = true → PArgs D Δ Γ sig es
  | [], [], _ => .nil
  | [], _ :: _, h => by simp [pargsB] at h
  | .val _ _ :: _, [], h | .prom _ :: _, [], h => by simp [pargsB] at h
  | .val _ _ :: _, .cap _ :: _, h | .prom _ :: _, .tm _ :: _, h => by simp [pargsB] at h
  | .prom _ :: _, .cap _ :: _, h => by unfold pargsB at h; exact .prom (pargsB_sound hc h)
  | .val m τ :: sig, .tm t :: es, h => by
    unfold pargsB at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
    refine .val (hasTyB_sound hc _ _ _ h₁) (fun hm => ?_) (pargsB_sound hc h₃)
    rcases h₂ with h₂ | h₂
    · rw [hm] at h₂; cases h₂
    · exact grB_iff.mp h₂

/-- The signature of a procedure at this call, if the arguments fit, and the capabilities are there, each once. -/
def calledB (D : Decls) (cons : List Sym) (ps : List TParam) (Δ : NCtx) (Γ : Ctx) (L : List (Cap × Ty)) (q : Ref) (es : List Actual) :
    Option (List ParamTy) :=
  match D.procSig q.sym with
  | some sig₀ =>
    let sig := sig₀.map (ParamTy.isubst q.inst)
    if instOkB D cons ps q.inst && pargsB D cons Δ Γ sig es && decide ((pCaps sig es).map Prod.fst).Nodup &&
      (pCaps sig es).all (fun e => decide (L.lookup e.1 = some e.2)) then some sig else none
  | none => none

theorem calledB_sound {D : Decls} {cons : List Sym} {ps : List TParam} {Δ : NCtx} (hc : ∀ g, D.conSig g ≠ none → g ∈ cons) {Γ : Ctx}
    {L : List (Cap × Ty)} {q : Ref} {es : List Actual} {sig : List ParamTy} (hq : q.inst.Within ps) (h : calledB D cons ps Δ Γ L q es = some sig) :
    D.HasProcSig q sig ∧ PArgs D Δ Γ sig es ∧ ((pCaps sig es).map Prod.fst).Nodup ∧ ∀ w τ, (w, τ) ∈ pCaps sig es → capsOf L w = some τ := by
  unfold calledB at h
  split at h
  case h_2 => cases h
  rename_i sig₀ h₀
  simp only at h
  split at h
  case isFalse => cases h
  rename_i h'
  cases h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := h'
  exact ⟨⟨sig₀, h₀, instOkB_sound hc hq h₁, rfl⟩, pargsB_sound hc h₂, h₃, fun w τ hm => of_decide_eq_true (List.all_eq_true.mp h₄ (w, τ) hm)⟩

def allInputsB (sig : List ParamTy) : Bool := sig.all (fun s => match s with | .val .out _ => false | _ => true)

theorem allInputsB_sound {sig : List ParamTy} (h : allInputsB sig = true) : AllInputs sig := by
  intro m τ hm
  have := List.all_eq_true.mp h _ hm
  cases m with
  | inp => rfl
  | out => cases this

/-- The type of what a channel carries, as payload and promises (§1.2). -/
def Ty.parts : Ty → Ty × List Ty
  | .msg τ (σ :: σs) => (τ, σ :: σs)
  | τ => (τ, [])

theorem Ty.parts_msgOf (μ : Ty) : μ.parts.1.msgOf μ.parts.2 = μ := by
  unfold Ty.parts
  split <;> rfl

def Ty.notMsgB : Ty → Bool
  | .msg _ _ => false
  | _ => true

theorem Ty.notMsgB_sound {τ : Ty} (h : τ.notMsgB = true) : τ.NotMsg := by
  intro a b e; subst e; cases h

/-- What the channel `k` carries, if one may send to it (`out`), or receive from it. -/
def carriedB (D : Decls) (cons : List Sym) (Δ : NCtx) (Γ : Ctx) (out : Bool) (k : Term) : Option Ty :=
  match inferT D Δ Γ none k with
  | some (.ch μ) => if hasTyB D cons Δ Γ k (.ch μ) && Γ.grB k then some μ else none
  | some (.snd μ) => if out && hasTyB D cons Δ Γ k (.snd μ) && Γ.grB k then some μ else none
  | some (.rcv μ) => if !out && hasTyB D cons Δ Γ k (.rcv μ) && Γ.grB k then some μ else none
  | _ => none

theorem carriedB_sound {D : Decls} {cons : List Sym} {Δ : NCtx} (hc : ∀ g, D.conSig g ≠ none → g ∈ cons) {Γ : Ctx} {out : Bool} {k : Term} {μ : Ty}
    (h : carriedB D cons Δ Γ out k = some μ) :
    (HasTy D Δ Γ k (.ch μ) ∨ (if out then HasTy D Δ Γ k (.snd μ) else HasTy D Δ Γ k (.rcv μ))) ∧ Γ.gr k := by
  unfold carriedB at h
  split at h
  · split at h
    · rename_i h'; cases h
      rw [Bool.and_eq_true] at h'
      exact ⟨.inl (hasTyB_sound hc _ _ _ h'.1), grB_iff.mp h'.2⟩
    · cases h
  · split at h
    · rename_i h'; cases h
      simp only [Bool.and_eq_true] at h'
      obtain ⟨⟨rfl, h₁⟩, h₂⟩ := h'
      exact ⟨.inr (hasTyB_sound hc _ _ _ h₁), grB_iff.mp h₂⟩
    · cases h
  · split at h
    · rename_i h'; cases h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h'
      obtain ⟨⟨rfl, h₁⟩, h₂⟩ := h'
      exact ⟨.inr (hasTyB_sound hc _ _ _ h₁), grB_iff.mp h₂⟩
    · cases h
  · cases h

/-- The binders of a receive are new, and there is one for each promise. -/
def bindsB (Γ : Ctx) (L : List (Cap × Ty)) (x : Var) (ys : List Var) (μ : Ty) : Bool :=
  (Γ x).isNone && (L.lookup (.pvar x)).isNone && ys.all (fun y => (Γ y).isNone && (L.lookup (.pvar y)).isNone) && decide (x :: ys).Nodup &&
    decide (ys.length = μ.parts.2.length) && μ.parts.1.notMsgB

theorem bindsB_sound {Γ : Ctx} {L : List (Cap × Ty)} {x : Var} {ys : List Var} {μ : Ty} (h : bindsB Γ L x ys μ = true) :
    Γ x = none ∧ capsOf L (.pvar x) = none ∧ (∀ y, y ∈ ys → Γ y = none ∧ capsOf L (.pvar y) = none) ∧ (x :: ys).Nodup ∧
      ys.length = μ.parts.2.length ∧ μ.parts.1.NotMsg := by
  unfold bindsB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩ := h
  refine ⟨h₁, h₂, fun y hy => ?_, h₄, h₅, Ty.notMsgB_sound h₆⟩
  have := List.all_eq_true.mp h₃ y hy
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at this
  exact this

/-- The element type of what `all` collects, if the template has it and the destination takes the set. -/
def elementB (D : Decls) (cons : List Sym) (Δ : NCtx) (Γ Γ₁ : Ctx) (d t : Term) : Option Ty :=
  ((inferAll D Δ Γ [d]).filterMap (fun τ => match τ with | .set τ => some τ | _ => none) ++ inferAll D Δ Γ₁ [t]).findSome? (fun τ =>
    if hasTyB D cons Δ Γ₁ t τ && hasTyB D cons Δ Γ d (.set τ) && τ.freeB D cons then some τ else none)

theorem elementB_sound {D : Decls} {cons : List Sym} {Δ : NCtx} (hc : ∀ g, D.conSig g ≠ none → g ∈ cons) {Γ Γ₁ : Ctx} {d t : Term} {τ : Ty}
    (h : elementB D cons Δ Γ Γ₁ d t = some τ) : HasTy D Δ Γ₁ t τ ∧ HasTy D Δ Γ d (.set τ) ∧ τ.NameFree D := by
  unfold elementB at h
  obtain ⟨o, _, h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  · rename_i h'
    cases h
    simp only [Bool.and_eq_true] at h'
    exact ⟨hasTyB_sound hc _ _ _ h'.1.1, hasTyB_sound hc _ _ _ h'.1.2, Ty.freeB_sound hc h'.2⟩
  · cases h

mutual

/-- The capabilities that occur in a process: the left side of `|` gets those that occur in it. -/
def Proc.capsIn : Proc → List Cap
  | .nil => []
  | .act a P => a.capsIn ++ P.capsIn
  | .ite _ _ P Q | .par P Q | .on _ _ _ P Q => P.capsIn ++ Q.capsIn
  | .newc _ _ _ P | .newf _ _ P | .ex _ _ P | .recvc _ _ _ P | .newce _ _ _ _ _ P => P.capsIn

def Action.capsIn : Action → List Cap
  | .bind w _ => [w]
  | .call _ es | .spawn _ es => es.filterMap (fun e => match e with | .cap w => some w | _ => none)
  | .group w _ es => w :: es.filterMap (fun e => match e with | .cap w => some w | _ => none)
  | .sendc _ _ ws => ws
  | _ => []

end

/-- `O;Γ;Δ;Π ⊢ P` (§2.5), for the forms of v0.13. `el` are the predicates that are eligible for `tabled all` and `@gpu all`. -/
def procB (D : Decls) (cons : List Sym) (ps : List TParam) (el : Sym → Bool) (O : List Var) : Ctx → NCtx → List (Cap × Ty) → Proc → Bool
  | Γ, _, L, .nil => O.all Γ.isG && L.isEmpty
  | Γ, Δ, L, .act (.unify t u) P => (sameTyB D cons Δ Γ t u).isSome && procB D cons ps el O (Γ.markEq t u) Δ L P
  | Γ, Δ, L, .act (.bind w t) P =>
    (match L.lookup w with
    | some τ => hasTyB D cons Δ Γ t τ && Γ.grB t && procB D cons ps el O Γ Δ (dropCaps [w] L) P
    | none => false)
  | Γ, Δ, L, .act (.wait k x) P =>
    (match inferT D Δ Γ none k with
    | some (.fut τ) => hasTyB D cons Δ Γ k (.fut τ) && Γ.grB k && (Γ x).isNone && (L.lookup (.pvar x)).isNone &&
        procB D cons ps el O (Γ.ext x τ .g) Δ L P
    | _ => false)
  | Γ, Δ, L, .act (.call q es) P =>
    (match calledB D cons ps Δ Γ L q es with
    | some sig => procB D cons ps el O (Γ.mark (Term.varsL (pOuts sig es))) Δ (dropCaps ((pCaps sig es).map Prod.fst) L) P
    | none => false)
  | Γ, Δ, L, .act (.spawn q es) P =>
    (match calledB D cons ps Δ Γ L q es with
    | some sig => allInputsB sig && procB D cons ps el O Γ Δ (dropCaps ((pCaps sig es).map Prod.fst) L) P
    | none => false)
  | Γ, Δ, L, .act (.group w q es) P =>
    (match calledB D cons ps Δ Γ L q es with
    | some sig => allInputsB sig && decide (w ∉ (pCaps sig es).map Prod.fst) && decide (L.lookup w = some Ty.outcome) &&
        procB D cons ps el O Γ Δ (dropCaps (w :: (pCaps sig es).map Prod.fst) L) P
    | none => false)
  | Γ, Δ, L, .act (.once p ū) P => (match queryB D cons ps Δ Γ p ū with | some Γ₁ => procB D cons ps el O Γ₁ Δ L P | none => false)
  | Γ, Δ, L, .act (.all kd d t p ū) P =>
    (match queryB D cons ps Δ Γ p ū with
    | some Γ₁ => (elementB D cons Δ Γ Γ₁ d t).isSome && Γ₁.grB t &&
        (decide (kd = .dfs) || (match p with | .user r => el r.sym | .builtin _ => false)) && procB D cons ps el O (Γ.mark d.vars) Δ L P
    | none => false)
  | Γ, Δ, L, .act (.sendc k t ws) P =>
    (match carriedB D cons Δ Γ true k with
    | some μ => hasTyB D cons Δ Γ t μ.parts.1 && Γ.grB t && decide ws.Nodup && decide (ws.length = μ.parts.2.length) &&
        (ws.zip μ.parts.2).all (fun e => decide (L.lookup e.1 = some e.2)) && procB D cons ps el O Γ Δ (dropCaps ws L) P
    | none => false)
  | _, _, _, .act (.send _ _) _ | _, _, _, .act (.recv _ _) _ | _, _, _, .newc _ _ _ _ => false
  | Γ, Δ, L, .ite p ū P Q =>
    (match queryB D cons ps Δ Γ p ū with | some Γ₁ => procB D cons ps el O Γ₁ Δ L P | none => false) && procB D cons ps el O Γ Δ L Q
  | Γ, Δ, L, .par P Q =>
    let here := P.capsIn
    procB D cons ps el O Γ Δ (L.filter (fun e => decide (e.1 ∈ here))) P && procB D cons ps el O Γ Δ (L.filter (fun e => decide (e.1 ∉ here))) Q
  | Γ, Δ, L, .newf φ τ P =>
    (Δ φ).isNone && (L.lookup (.fut φ)).isNone && procB D cons ps el O Γ (Δ.ext φ (.fut τ)) ((.fut φ, τ) :: L) P
  | Γ, Δ, L, .ex x τ P => (Γ x).isNone && (L.lookup (.pvar x)).isNone && procB D cons ps el O (Γ.ext x τ .u) Δ L P
  | Γ, Δ, L, .recvc k x ys P =>
    (match carriedB D cons Δ Γ false k with
    | some μ => bindsB Γ L x ys μ && procB D cons ps el O (Γ.ext x μ.parts.1 .g) Δ ((ys.map Cap.pvar).zip μ.parts.2 ++ L) P
    | none => false)
  | Γ, Δ, L, .on k x ys P Q =>
    (match carriedB D cons Δ Γ false k with
    | some μ => bindsB Γ L x ys μ && procB D cons ps el O (Γ.ext x μ.parts.1 .g) Δ ((ys.map Cap.pvar).zip μ.parts.2 ++ L) P
    | none => false) && procB D cons ps el O Γ Δ L Q
  | Γ, Δ, L, .newce c cp cm μ _ P =>
    (Δ c).isNone && (Δ cp).isNone && (Δ cm).isNone && decide (c ≠ cp) && decide (c ≠ cm) && decide (cp ≠ cm) &&
      procB D cons ps el O Γ (((Δ.ext c (.ch μ)).ext cp (.snd μ)).ext cm (.rcv μ)) L P

section Processes

variable {D : Decls} {cons : List Sym} {ps : List TParam} {el : Sym → Bool} {O : List Var} {O' : VSet}

theorem procB_sound (hc : ∀ g, D.conSig g ≠ none → g ∈ cons) (hel : ∀ p, el p = true → D.gpuEligible p) (hO : ∀ x, O' x → x ∈ O) :
    ∀ (P : Proc) {Γ : Ctx} {Δ : NCtx} {L : List (Cap × Ty)}, refsWithin ps P.refs → procB D cons ps el O Γ Δ L P = true → Typed D O' Γ Δ (capsOf L) P
  | .nil, Γ, Δ, L, _, h => by
    unfold procB at h
    rw [Bool.and_eq_true] at h
    refine .nil (fun x hx => List.all_eq_true.mp h.1 x (hO x hx)) (fun w => ?_)
    rw [List.isEmpty_iff.mp h.2]; rfl
  | .act (.unify t u) P, Γ, Δ, L, hr, h => by
    unfold procB at h
    rw [Bool.and_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨⟨τ, h₁⟩, h₂⟩ := h
    obtain ⟨a, b⟩ := sameTyB_sound hc h₁
    exact .unify a b (procB_sound hc hel hO P (refsWithin.right hr) h₂)
  | .act (.bind w t) P, Γ, Δ, L, hr, h => by
    unfold procB at h
    split at h
    case h_2 => cases h
    rename_i τ hw
    simp only [Bool.and_eq_true] at h
    have := procB_sound hc hel hO P (refsWithin.right hr) h.2
    rw [capsOf_dropCap] at this
    exact .bind hw (hasTyB_sound hc _ _ _ h.1.1) (grB_iff.mp h.1.2) this
  | .act (.wait k x) P, Γ, Δ, L, hr, h => by
    unfold procB at h
    split at h
    case h_2 => cases h
    rename_i τ _
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := h
    exact .wait (hasTyB_sound hc _ _ _ h₁) (grB_iff.mp h₂) h₃ h₄ (procB_sound hc hel hO P (refsWithin.right hr) h₅)
  | .act (.call q es) P, Γ, Δ, L, hr, h => by
    unfold procB at h
    split at h
    case h_2 => cases h
    rename_i sig hs
    obtain ⟨a, b, c, d⟩ := calledB_sound hc (hr q (List.mem_append_left _ List.mem_cons_self)) hs
    have := procB_sound hc hel hO P (refsWithin.right hr) h
    rw [capsOf_dropCaps] at this
    exact .call a b c d this
  | .act (.spawn q es) P, Γ, Δ, L, hr, h => by
    unfold procB at h
    split at h
    case h_2 => cases h
    rename_i sig hs
    rw [Bool.and_eq_true] at h
    obtain ⟨a, b, c, d⟩ := calledB_sound hc (hr q (List.mem_append_left _ List.mem_cons_self)) hs
    have := procB_sound hc hel hO P (refsWithin.right hr) h.2
    rw [capsOf_dropCaps] at this
    exact .spawn a (allInputsB_sound h.1) b c d this
  | .act (.group w q es) P, Γ, Δ, L, hr, h => by
    unfold procB at h
    split at h
    case h_2 => cases h
    rename_i sig hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := h
    obtain ⟨a, b, c, d⟩ := calledB_sound hc (hr q (List.mem_append_left _ List.mem_cons_self)) hs
    have := procB_sound hc hel hO P (refsWithin.right hr) h₄
    rw [capsOf_dropCaps] at this
    exact .group a (allInputsB_sound h₁) b c d h₂ h₃ this
  | .act (.once p ū) P, Γ, Δ, L, hr, h => by
    unfold procB at h
    split at h
    case h_2 => cases h
    rename_i Γ₁ hq
    exact .once (queryB_sound hc (refsWithin.left hr) hq) (procB_sound hc hel hO P (refsWithin.right hr) h)
  | .act (.all kd d t p ū) P, Γ, Δ, L, hr, h => by
    unfold procB at h
    split at h
    case h_2 => cases h
    rename_i Γ₁ hq
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Option.isSome_iff_exists] at h
    obtain ⟨⟨⟨⟨τ, h₁⟩, h₂⟩, h₃⟩, h₄⟩ := h
    obtain ⟨a, b, c⟩ := elementB_sound hc h₁
    refine .all (queryB_sound hc (refsWithin.left hr) hq) a (grB_iff.mp h₂) b c (fun hk => ?_) (procB_sound hc hel hO P (refsWithin.right hr) h₄)
    have h₃ := h₃.resolve_left hk
    cases p with
    | user r => exact hel _ h₃
    | builtin _ => cases h₃
  | .act (.sendc k t ws) P, Γ, Δ, L, hr, h => by
    unfold procB at h
    split at h
    case h_2 => cases h
    rename_i μ hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩ := h
    obtain ⟨a, b⟩ := carriedB_sound hc hk
    have := procB_sound hc hel hO P (refsWithin.right hr) h₆
    rw [capsOf_dropCaps] at this
    exact .sendc (τ := μ.parts.1) (σs := μ.parts.2) (by rw [Ty.parts_msgOf]; exact a) b (hasTyB_sound hc _ _ _ h₁) (grB_iff.mp h₂) h₃ h₄
      (fun w σ hm => of_decide_eq_true (List.all_eq_true.mp h₅ (w, σ) hm)) this
  | .act (.send _ _) _, _, _, _, _, h | .act (.recv _ _) _, _, _, _, _, h | .newc _ _ _ _, _, _, _, _, h => by simp [procB] at h
  | .ite p ū P Q, Γ, Δ, L, hr, h => by
    unfold procB at h
    rw [Bool.and_eq_true] at h
    obtain ⟨h₁, h₂⟩ := h
    split at h₁
    case h_2 => cases h₁
    rename_i Γ₁ hq
    exact .ite (queryB_sound hc (refsWithin.left hr) hq) (procB_sound hc hel hO P (refsWithin.left (refsWithin.right hr)) h₁)
      (procB_sound hc hel hO Q (refsWithin.right (refsWithin.right hr)) h₂)
  | .par P Q, Γ, Δ, L, hr, h => by
    unfold procB at h
    simp only [Bool.and_eq_true] at h
    refine .par (fun w => ?_) (procB_sound hc hel hO P (refsWithin.left hr) h.1) (procB_sound hc hel hO Q (refsWithin.right hr) h.2)
    rw [capsOf_filter (fun w => decide (w ∈ P.capsIn)), capsOf_filter (fun w => decide (w ∉ P.capsIn))]
    by_cases hw : w ∈ P.capsIn
    · exact .inr (by simp [hw])
    · exact .inl (by simp [hw])
  | .newf φ τ P, Γ, Δ, L, hr, h => by
    unfold procB at h
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    have := procB_sound hc hel hO P hr h.2
    rw [capsOf_cons] at this
    exact .newf h.1.1 h.1.2 this
  | .ex x τ P, Γ, Δ, L, hr, h => by
    unfold procB at h
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    exact .ex h.1.1 h.1.2 (procB_sound hc hel hO P hr h.2)
  | .recvc k x ys P, Γ, Δ, L, hr, h => by
    unfold procB at h
    split at h
    case h_2 => cases h
    rename_i μ hk
    rw [Bool.and_eq_true] at h
    obtain ⟨a, b⟩ := carriedB_sound hc hk
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := bindsB_sound h.1
    have := procB_sound hc hel hO P hr h.2
    rw [capsOf_append] at this
    exact .recvc (τ := μ.parts.1) (σs := μ.parts.2) (by rw [Ty.parts_msgOf]; exact a) b b₁ b₂ b₃ b₄ b₅ b₆ this
  | .on k x ys P Q, Γ, Δ, L, hr, h => by
    unfold procB at h
    rw [Bool.and_eq_true] at h
    obtain ⟨h, h'⟩ := h
    split at h
    case h_2 => cases h
    rename_i μ hk
    rw [Bool.and_eq_true] at h
    obtain ⟨a, b⟩ := carriedB_sound hc hk
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := bindsB_sound h.1
    have := procB_sound hc hel hO P (refsWithin.left hr) h.2
    rw [capsOf_append] at this
    exact .on (τ := μ.parts.1) (σs := μ.parts.2) (by rw [Ty.parts_msgOf]; exact a) b b₁ b₂ b₃ b₄ b₅ b₆ this
      (procB_sound hc hel hO Q (refsWithin.right hr) h')
  | .newce c cp cm μ κ P, Γ, Δ, L, hr, h => by
    unfold procB at h
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩, h₇⟩ := h
    exact .newce h₁ h₂ h₃ h₄ h₅ h₆ (procB_sound hc hel hO P hr h₇)

end Processes

end StreamLog
