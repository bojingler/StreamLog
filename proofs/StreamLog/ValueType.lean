/-
StreamLog v0.13.14, §1.3, §2.2: **whether a term is a value of a type**, as a function, for the base types, the data types at base types and sets of a base type
(`valueTy`). It is needed for what comes in from the environment (R-IN), and for the values that the evaluation of a clause gives to `∃` (§3.6).
-/
import StreamLog.Local

namespace StreamLog

/-- A base type, in which no name occurs. -/
def Ty.isBase : Ty → Bool
  | .base _ => true
  | _ => false

theorem Ty.NameFree.of_isBase {D : Decls} {τ : Ty} (h : τ.isBase = true) : τ.NameFree D := by
  cases τ <;> first | (cases h; done) | (intro hn; cases hn)

theorem instOf_base {D : Decls} : ∀ (πs : List TParam) (τs : List Ty), (∀ τ, τ ∈ τs → τ.isBase = true) →
    InstSubst D (instOf πs τs)
  | [], _, _ => fun π h => Ty.NameFree.param D h
  | _ :: _, [], _ => fun π h => Ty.NameFree.param D h
  | π' :: πs, τ :: τs, h => fun π hπ => by
    unfold instOf
    split
    · exact .of_isBase (h τ List.mem_cons_self)
    · exact instOf_base πs τs (fun t ht => h t (List.mem_cons_of_mem _ ht)) π hπ

mutual

/-- Whether the term is a value of the type: of a base type, of a data type at base types, or a set of a base type. -/
def valueTy (D : Decls) : Term → Ty → Bool
  | .const (.int _), .base .int => true
  | .const (.int _), .base .rat => true
  | .const (.rat q), .base .rat => decide (q.den ≠ 1)
  | .const (.str _), .base .string => true
  | .const (.sym a), .data δ targs =>
    decide (D.constOf a = some δ) && targs.all Ty.isBase &&
      (match D.dataParams δ with | some πs => decide (targs.length = πs.length) | none => false)
  | .con g args, .data δ targs =>
    targs.all Ty.isBase &&
      (match D.conSig g, D.dataParams δ with
       | some (τs, δ'), some πs =>
         decide (δ' = δ ∧ targs.length = πs.length ∧ args.length = τs.length) &&
           valueTyL D args (τs.map (Ty.isubst (instOf πs targs)))
       | _, _ => false)
  | .setv vs, .set τ => τ.isBase && valueTyA D vs τ
  | _, _ => false

def valueTyL (D : Decls) : List Term → List Ty → Bool
  | t :: ts, τ :: τs => valueTy D t τ && valueTyL D ts τs
  | [], _ => true
  | _ :: _, [] => false

def valueTyA (D : Decls) : List Term → Ty → Bool
  | [], _ => true
  | t :: ts, τ => valueTy D t τ && valueTyA D ts τ

end

mutual

theorem valueTy_sound {D : Decls} {Γ : Ctx} : ∀ (t : Term) (τ : Ty), valueTy D t τ = true →
    HasTy D NCtx.empty Γ t τ
  | .const c, τ, h => by
    unfold valueTy at h
    split at h
    · rename_i e; cases e; exact .const .int
    · rename_i e; cases e; exact .const .intRat
    · rename_i e; cases e; exact .const (.rat (by simpa using h))
    · rename_i e; cases e; exact .const .str
    · rename_i a δ targs e
      cases e
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
      split at h₃
      · rename_i πs hπ
        exact .const (.sym h₁ hπ (by simpa using h₃) (instOf_base πs targs h₂))
      · cases h₃
    · rename_i e; cases e
    · rename_i e; cases e
    · cases h
  | .con g args, τ, h => by
    unfold valueTy at h
    split at h <;> rename_i e <;> try (cases e; done)
    · rename_i δ targs
      cases e
      simp only [Bool.and_eq_true, List.all_eq_true] at h
      obtain ⟨h₂, h₃⟩ := h
      split at h₃
      · rename_i τs δ' πs hs hπ
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h₃
        obtain ⟨⟨rfl, h₄, h₅⟩, h₆⟩ := h₃
        exact .con ⟨τs, πs, hs, hπ, h₄, instOf_base πs targs h₂, rfl⟩ (by simpa using h₅) (valueTyL_sound args _ h₆)
      · cases h₃
    · cases h
  | .setv vs, τ, h => by
    unfold valueTy at h
    split at h <;> rename_i e <;> try (cases e; done)
    · rename_i σ
      cases e
      rw [Bool.and_eq_true] at h
      exact .set (valueTyA_sound vs σ h.2) (.of_isBase h.1)
    · cases h
  | .var _, _, h => by unfold valueTy at h; cases h
  | .name _, _, h => by unfold valueTy at h; cases h

theorem valueTyL_sound {D : Decls} {Γ : Ctx} : ∀ (ts : List Term) (τs : List Ty), valueTyL D ts τs = true →
    ∀ p, p ∈ ts.zip τs → HasTy D NCtx.empty Γ p.1 p.2
  | [], _, _ => fun p hp => by simp at hp
  | _ :: _, [], h => by cases h
  | t :: ts, τ :: τs, h => fun p hp => by
    unfold valueTyL at h
    rw [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hp with hp | hp
    · rw [hp]; exact valueTy_sound t τ h.1
    · exact valueTyL_sound ts τs h.2 p hp

theorem valueTyA_sound {D : Decls} {Γ : Ctx} : ∀ (ts : List Term) (τ : Ty), valueTyA D ts τ = true →
    ∀ v, v ∈ ts → HasTy D NCtx.empty Γ v τ
  | [], _, _ => fun v hv => by cases hv
  | t :: ts, τ, h => fun v hv => by
    unfold valueTyA at h
    rw [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hv with hv | hv
    · rw [hv]; exact valueTy_sound t τ h.1
    · exact valueTyA_sound ts τ h.2 v hv

end

end StreamLog
