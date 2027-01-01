/-
StreamLog v0.13.14, §1.3, §2.2: **whether a term is a value of a type**, as a function, (`valueTy`), and whether names
occur in the values of a type (`Ty.freeB`). It is needed for what comes in from the environment (R-IN), and for the values that the evaluation of a clause gives to `∃` (§3.6).
-/
import StreamLog.Local

namespace StreamLog

/-! ### Types without names -/

/-- The types that occur in the values of a type, one step down; nothing, if the type has names of its own. `cons` lists the constructors. -/
def Ty.inside (D : Decls) (cons : List Sym) : Ty → Option (List Ty)
  | .base _ => some []
  | .set τ => some [τ]
  | .data δ targs => some (targs ++ cons.flatMap (fun g => match D.conSig g, D.dataParams δ with
    | some (τs, δ'), some πs => if δ' = δ then τs.map (Ty.isubst (instOf πs targs)) else []
    | _, _ => []))
  | .param π => if π.nf then some [] else none
  | _ => none

/-- Goes down from the types `todo`; `seen` have been looked at. -/
def Ty.freeFrom (D : Decls) (cons : List Sym) : Nat → List Ty → List Ty → Bool
  | _, _, [] => true
  | 0, _, _ :: _ => false
  | n + 1, seen, τ :: todo =>
    if τ ∈ seen then Ty.freeFrom D cons n seen todo
    else match τ.inside D cons with
      | some τs => Ty.freeFrom D cons n (τ :: seen) (τs ++ todo)
      | none => false

/-- Whether no name occurs in the values of the type (§1.2). -/
def Ty.freeB (D : Decls) (cons : List Sym) (τ : Ty) : Bool := Ty.freeFrom D cons 200 [] [τ]

/-- If the way down ends, every type on it is closed under `inside`, but for those still to be looked at. -/
theorem Ty.freeFrom_sound {D : Decls} {cons : List Sym} : ∀ (n : Nat) (seen todo : List Ty),
    (∀ τ, τ ∈ seen → ∃ τs, τ.inside D cons = some τs ∧ ∀ σ, σ ∈ τs → σ ∈ seen ∨ σ ∈ todo) →
    Ty.freeFrom D cons n seen todo = true →
    ∃ S : List Ty, (∀ τ, τ ∈ seen ∨ τ ∈ todo → τ ∈ S) ∧ ∀ τ, τ ∈ S → ∃ τs, τ.inside D cons = some τs ∧ ∀ σ, σ ∈ τs → σ ∈ S
  | n, seen, [], hs, _ => ⟨seen, fun τ h => h.elim id (fun h => by cases h), fun τ h => by
      obtain ⟨τs, h₁, h₂⟩ := hs τ h
      exact ⟨τs, h₁, fun σ hσ => (h₂ σ hσ).elim id (fun h => by cases h)⟩⟩
  | 0, _, _ :: _, _, h => by unfold Ty.freeFrom at h; cases h
  | n + 1, seen, τ :: todo, hs, h => by
    unfold Ty.freeFrom at h
    split at h
    · rename_i hin
      obtain ⟨S, h₁, h₂⟩ := Ty.freeFrom_sound n seen todo (fun σ hσ => by
        obtain ⟨τs, h₁, h₂⟩ := hs σ hσ
        refine ⟨τs, h₁, fun ρ hρ => ?_⟩
        rcases h₂ ρ hρ with h | h
        · exact .inl h
        · rcases List.mem_cons.mp h with rfl | h
          · exact .inl hin
          · exact .inr h) h
      refine ⟨S, fun σ hσ => ?_, h₂⟩
      rcases hσ with hσ | hσ
      · exact h₁ σ (.inl hσ)
      · rcases List.mem_cons.mp hσ with rfl | hσ
        · exact h₁ σ (.inl hin)
        · exact h₁ σ (.inr hσ)
    · split at h
      · rename_i τs hb
        obtain ⟨S, h₁, h₂⟩ := Ty.freeFrom_sound n (τ :: seen) (τs ++ todo) (fun σ hσ => by
          rcases List.mem_cons.mp hσ with rfl | hσ
          · exact ⟨τs, hb, fun ρ hρ => .inr (List.mem_append_left _ hρ)⟩
          · obtain ⟨τs', h₁, h₂⟩ := hs σ hσ
            refine ⟨τs', h₁, fun ρ hρ => ?_⟩
            rcases h₂ ρ hρ with h | h
            · exact .inl (List.mem_cons_of_mem _ h)
            · rcases List.mem_cons.mp h with rfl | h
              · exact .inl List.mem_cons_self
              · exact .inr (List.mem_append_right _ h)) h
        refine ⟨S, fun σ hσ => ?_, h₂⟩
        rcases hσ with hσ | hσ
        · exact h₁ σ (.inl (List.mem_cons_of_mem _ hσ))
        · rcases List.mem_cons.mp hσ with rfl | hσ
          · exact h₁ σ (.inl List.mem_cons_self)
          · exact h₁ σ (.inr (List.mem_append_right _ hσ))
      · cases h

/-- **Where `freeB` says so, the type is name-free**, if `cons` holds all constructors. -/
theorem Ty.freeB_sound {D : Decls} {cons : List Sym} (hc : ∀ g, D.conSig g ≠ none → g ∈ cons) {τ : Ty}
    (h : τ.freeB D cons = true) : τ.NameFree D := by
  obtain ⟨S, h₁, h₂⟩ := Ty.freeFrom_sound 200 [] [τ] (fun _ h => by cases h) h
  have key : ∀ σ, σ.HasNames D → σ ∉ S := by
    intro σ hn
    induction hn with
    | ch | fut | snd | rcv | msg => intro hs; obtain ⟨_, hb, _⟩ := h₂ _ hs; cases hb
    | param hnf => intro hs; obtain ⟨_, hb, _⟩ := h₂ _ hs; simp [Ty.inside, hnf] at hb
    | set _ ih =>
      intro hs
      obtain ⟨τs, hb, hall⟩ := h₂ _ hs
      cases hb
      exact ih (hall _ List.mem_cons_self)
    | arg hm _ ih =>
      intro hs
      obtain ⟨τs, hb, hall⟩ := h₂ _ hs
      cases hb
      exact ih (hall _ (List.mem_append_left _ hm))
    | @data δ g τs πs targs τ hg hπ _ hm _ ih =>
      intro hs
      obtain ⟨τs', hb, hall⟩ := h₂ _ hs
      cases hb
      refine ih (hall _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, hc g (by rw [hg]; simp), ?_⟩)))
      simp only [hg, hπ, ite_true]
      exact List.mem_map.mpr ⟨τ, hm, rfl⟩
  exact fun hn => key τ hn (h₁ τ (.inr List.mem_cons_self))

theorem instOf_free {D : Decls} : ∀ (πs : List TParam) (τs : List Ty), (∀ τ, τ ∈ τs → τ.NameFree D) →
    InstSubst D (instOf πs τs)
  | [], _, _ => fun π h => Ty.NameFree.param D h
  | _ :: _, [], _ => fun π h => Ty.NameFree.param D h
  | π' :: πs, τ :: τs, h => fun π hπ => by
    unfold instOf
    split
    · exact h τ List.mem_cons_self
    · exact instOf_free πs τs (fun t ht => h t (List.mem_cons_of_mem _ ht)) π hπ

/-! ### Values of a type -/

mutual

/-- Whether the term is a value of the type: a constant, a term of a data type, or a set of values, at types without names (`cons` lists the constructors). -/
def valueTy (D : Decls) (cons : List Sym) : Term → Ty → Bool
  | .const (.int _), .base .int => true
  | .const (.int _), .base .rat => true
  | .const (.rat q), .base .rat => decide (q.den ≠ 1)
  | .const (.str _), .base .string => true
  | .const (.sym a), .data δ targs =>
    decide (D.constOf a = some δ) && targs.all (Ty.freeB D cons) &&
      (match D.dataParams δ with | some πs => decide (targs.length = πs.length) | none => false)
  | .con g args, .data δ targs =>
    targs.all (Ty.freeB D cons) &&
      (match D.conSig g, D.dataParams δ with
       | some (τs, δ'), some πs =>
         decide (δ' = δ ∧ targs.length = πs.length ∧ args.length = τs.length) &&
           valueTyL D cons args (τs.map (Ty.isubst (instOf πs targs)))
       | _, _ => false)
  | .setv vs, .set τ => τ.freeB D cons && valueTyA D cons vs τ
  | _, _ => false

def valueTyL (D : Decls) (cons : List Sym) : List Term → List Ty → Bool
  | t :: ts, τ :: τs => valueTy D cons t τ && valueTyL D cons ts τs
  | [], _ => true
  | _ :: _, [] => false

def valueTyA (D : Decls) (cons : List Sym) : List Term → Ty → Bool
  | [], _ => true
  | t :: ts, τ => valueTy D cons t τ && valueTyA D cons ts τ

end

mutual

theorem valueTy_sound {D : Decls} {cons : List Sym} {Γ : Ctx} (hcons : ∀ g, D.conSig g ≠ none → g ∈ cons) : ∀ (t : Term) (τ : Ty), valueTy D cons t τ = true →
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
        exact .const (.sym h₁ hπ (by simpa using h₃) (instOf_free πs targs (fun τ hτ => Ty.freeB_sound hcons (h₂ τ hτ))))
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
        exact .con ⟨τs, πs, hs, hπ, h₄, instOf_free πs targs (fun τ hτ => Ty.freeB_sound hcons (h₂ τ hτ)), rfl⟩ (by simpa using h₅) (valueTyL_sound hcons args _ h₆)
      · cases h₃
    · cases h
  | .setv vs, τ, h => by
    unfold valueTy at h
    split at h <;> rename_i e <;> try (cases e; done)
    · rename_i σ
      cases e
      rw [Bool.and_eq_true] at h
      exact .set (valueTyA_sound hcons vs σ h.2) (Ty.freeB_sound hcons h.1)
    · cases h
  | .var _, _, h => by unfold valueTy at h; cases h
  | .name _, _, h => by unfold valueTy at h; cases h

theorem valueTyL_sound {D : Decls} {cons : List Sym} {Γ : Ctx} (hcons : ∀ g, D.conSig g ≠ none → g ∈ cons) : ∀ (ts : List Term) (τs : List Ty), valueTyL D cons ts τs = true →
    ∀ p, p ∈ ts.zip τs → HasTy D NCtx.empty Γ p.1 p.2
  | [], _, _ => fun p hp => by simp at hp
  | _ :: _, [], h => by cases h
  | t :: ts, τ :: τs, h => fun p hp => by
    unfold valueTyL at h
    rw [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hp with hp | hp
    · rw [hp]; exact valueTy_sound hcons t τ h.1
    · exact valueTyL_sound hcons ts τs h.2 p hp

theorem valueTyA_sound {D : Decls} {cons : List Sym} {Γ : Ctx} (hcons : ∀ g, D.conSig g ≠ none → g ∈ cons) : ∀ (ts : List Term) (τ : Ty), valueTyA D cons ts τ = true →
    ∀ v, v ∈ ts → HasTy D NCtx.empty Γ v τ
  | [], _, _ => fun v hv => by cases hv
  | t :: ts, τ, h => fun v hv => by
    unfold valueTyA at h
    rw [Bool.and_eq_true] at h
    rcases List.mem_cons.mp hv with hv | hv
    · rw [hv]; exact valueTy_sound hcons t τ h.1
    · exact valueTyA_sound hcons ts τ h.2 v hv

end

end StreamLog
