/-
StreamLog v0.13.12, §1.2: **the canonical order `≺`, and the set value of a finite set**.

§1.2 states that for each closed value type `≺` is a strict total order on its name-free
values. `Program.OrderOk` is that statement for the order `Program.lt` of the program, at the
values of each type in the empty world (a value of a name-free type is typed there,
`HasTy.to_empty_world`). From it, by insertion sort with removal of duplicates, every finite
set of values of one name-free type has a canonical listing (`setOf_exists`), which `Theorem2`
assumed for every finite list of terms (`SetValuesExist`).

That statement is itself a theorem for the order that §1.2 defines. `Term.Prec rank` is that
definition, clause by clause: numbers by size (integers and rationals are one order), strings by
their scalar values, values of data types by the declaration order `rank` of their constructors
and constants and then argument by argument, sets as their listed sequences. When `rank` is
injective on the alternatives of each declaration and no symbol is both a constant and a
constructor (`Decls.RankOk`), it is a strict total order on the values of each type
(`Term.Prec.orderOk`), so `OrderOk` asks for nothing beyond §1.2 (`orderOk_of_prec`).
-/
import StreamLog.Theorem2
import StreamLog.Levels
import StreamLog.Theorem4v13Inst

namespace StreamLog

/-! ### Strict total orders and canonical listings -/

/-- `≺` is a strict total order on the values `X`: irreflexive, transitive, and any two
distinct values are comparable. -/
structure Program.StrictOrderOn (P : Program) (X : Term → Prop) : Prop where
  irrefl : ∀ v, X v → ¬ P.lt v v
  trans : ∀ u v w, X u → X v → X w → P.lt u v → P.lt v w → P.lt u w
  total : ∀ v w, X v → X w → v ≠ w → P.lt v w ∨ P.lt w v

/-- A strict total order is one in the sense of Lemma 6(c). -/
theorem Program.StrictOrderOn.strictTotalOn {P : Program} {X : Term → Prop}
    (h : P.StrictOrderOn X) : P.StrictTotalOn X :=
  ⟨fun v w hv hw hvw hwv => h.irrefl v hv (h.trans v w v hv hw hv hvw hwv), h.total⟩

/-- **§1.2**: for each type, `≺` is a strict total order on its name-free values (the values
typed in the empty world). -/
def Program.OrderOk (P : Program) : Prop :=
  ∀ τ : Ty, P.StrictOrderOn (fun v => HasTy P.D NCtx.empty Ctx.empty v τ)

section Listing

variable {P : Program} {X : Term → Prop}

/-- Insertion into a canonical listing. -/
theorem canonical_insert (h : P.StrictOrderOn X) {v : Term} (hv : X v) :
    ∀ ws : List Term, (∀ w, w ∈ ws → X w) → P.canonical ws →
      ∃ ws', P.canonical ws' ∧ ∀ w, w ∈ ws' ↔ w = v ∨ w ∈ ws
  | [], _, _ => ⟨[v], List.pairwise_singleton _ _, by simp⟩
  | u :: ws, hX, hc => by
    have hu : X u := hX u List.mem_cons_self
    unfold Program.canonical at hc ⊢
    have hc' := List.pairwise_cons.mp hc
    by_cases e : v = u
    · subst e
      exact ⟨v :: ws, hc, fun w => by simp [List.mem_cons]⟩
    · rcases h.total v u hv hu e with hl | hl
      · refine ⟨v :: u :: ws, List.pairwise_cons.mpr ⟨fun w hw => ?_, hc⟩, fun w => by
          simp [List.mem_cons]⟩
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hl
        · exact h.trans v u w hv hu (hX w (List.mem_cons_of_mem _ hw)) hl (hc'.1 w hw)
      · obtain ⟨ws', hc₁, hm⟩ := canonical_insert h hv ws
          (fun w hw => hX w (List.mem_cons_of_mem _ hw)) hc'.2
        refine ⟨u :: ws', List.pairwise_cons.mpr ⟨fun w hw => ?_, hc₁⟩, fun w => ?_⟩
        · rcases (hm w).mp hw with rfl | hw
          · exact hl
          · exact hc'.1 w hw
        · rw [List.mem_cons, hm w, List.mem_cons]
          exact ⟨fun h => h.elim (fun e => .inr (.inl e)) (fun h => h.imp id Or.inr),
            fun h => h.elim (fun e => .inr (.inl e)) (fun h => h.imp id Or.inr)⟩

/-- A finite list of values on which `≺` is a strict total order has a canonical listing. -/
theorem canonical_exists (h : P.StrictOrderOn X) :
    ∀ A : List Term, (∀ v, v ∈ A → X v) →
      ∃ ws, P.canonical ws ∧ ∀ w, w ∈ ws ↔ w ∈ A
  | [], _ => ⟨[], List.Pairwise.nil, by simp⟩
  | v :: A, hX => by
    obtain ⟨ws, hc, hm⟩ := canonical_exists h A (fun w hw => hX w (List.mem_cons_of_mem _ hw))
    obtain ⟨ws', hc', hm'⟩ := canonical_insert h (hX v List.mem_cons_self) ws
      (fun w hw => hX w (List.mem_cons_of_mem _ ((hm w).mp hw))) hc
    exact ⟨ws', hc', fun w => by rw [hm' w, hm w, List.mem_cons]⟩

/-- **A finite set of values has a set value**, where `≺` is a strict total order on them. -/
theorem setOf_exists (h : P.StrictOrderOn X) {Y : Term → Prop} (hY : ∀ v, Y v → X v)
    (hfin : ∃ l : List Term, ∀ v, Y v → v ∈ l) : ∃ s, SetOf P Y s := by
  classical
  obtain ⟨l, hl⟩ := hfin
  obtain ⟨ws, hc, hm⟩ := canonical_exists h (l.filter (fun v => Y v))
    (fun v hv => hY v (by simpa using (List.mem_filter.mp hv).2))
  refine ⟨_, ws, rfl, hc, fun v => ?_⟩
  rw [hm v, List.mem_filter]
  exact ⟨fun hv => by simpa using hv.2, fun hv => ⟨hl v hv, by simpa using hv⟩⟩

end Listing

/-! ### The order of §1.2 -/

/-- The number of a numeric literal: integers and rationals are one order. -/
def Const.num : Const → Option Rat
  | .int n => some n
  | .rat q => some q
  | _ => none

/-- The head symbol of a value of a data type. -/
def Term.headSym : Term → Option Sym
  | .const (.sym a) => some a
  | .con g _ => some g
  | _ => none

mutual
/-- **`v ≺ w` (§1.2)**, where `rank` numbers the constants and constructors in the order of
their declarations. -/
inductive Term.Prec (rank : Sym → Nat) : Term → Term → Prop where
  /-- base types: numeric order for `int` and `rat` -/
  | num {a b : Const} {p q : Rat} :
      a.num = some p → b.num = some q → p < q → Term.Prec rank (.const a) (.const b)
  /-- `string`: lexicographic by scalar values, a proper prefix being smaller -/
  | str {s s' : String} : s < s' → Term.Prec rank (.const (.str s)) (.const (.str s'))
  /-- data types: different head symbols by declaration order -/
  | head {v w : Term} {g g' : Sym} :
      v.headSym = some g → w.headSym = some g' → rank g < rank g' → Term.Prec rank v w
  /-- data types: the same constructor, lexicographically by the arguments -/
  | args {g : Sym} {vs ws : List Term} :
      Term.PrecL rank vs ws → Term.Prec rank (.con g vs) (.con g ws)
  /-- `set(τ)`: as element sequences, lexicographically -/
  | setv {vs ws : List Term} :
      Term.PrecL rank vs ws → Term.Prec rank (.setv vs) (.setv ws)
/-- The lexicographic order of sequences, a proper prefix being smaller. -/
inductive Term.PrecL (rank : Sym → Nat) : List Term → List Term → Prop where
  | nil {w : Term} {ws : List Term} : Term.PrecL rank [] (w :: ws)
  | head {v w : Term} {vs ws : List Term} :
      Term.Prec rank v w → Term.PrecL rank (v :: vs) (w :: ws)
  | tail {v : Term} {vs ws : List Term} :
      Term.PrecL rank vs ws → Term.PrecL rank (v :: vs) (v :: ws)
end

section Prec

variable {rank : Sym → Nat}

mutual
theorem Term.Prec.irrefl : ∀ v : Term, ¬ Term.Prec rank v v
  | .var _, h => by cases h with | head h _ _ => cases h
  | .const a, h => by
    cases h with
    | num h₁ h₂ hl => rw [h₁] at h₂; cases h₂; exact Rat.lt_irrefl hl
    | str hl => exact Std.lt_irrefl hl
    | head h₁ h₂ hl => rw [h₁] at h₂; cases h₂; exact Nat.lt_irrefl _ hl
  | .con g vs, h => by
    cases h with
    | head h₁ h₂ hl => rw [h₁] at h₂; cases h₂; exact Nat.lt_irrefl _ hl
    | args hl => exact Term.PrecL.irrefl vs hl
  | .name _, h => by cases h with | head h _ _ => cases h
  | .setv vs, h => by
    cases h with
    | head h _ _ => cases h
    | setv hl => exact Term.PrecL.irrefl vs hl
theorem Term.PrecL.irrefl : ∀ vs : List Term, ¬ Term.PrecL rank vs vs
  | [], h => by cases h
  | v :: vs, h => by
    cases h with
    | head h => exact Term.Prec.irrefl v h
    | tail h => exact Term.PrecL.irrefl vs h
end

theorem Const.num_none_of_sym {t : Term} {a : Const} {g : Sym} {p : Rat}
    (h : t.headSym = some g) (e : t = .const a) (hp : a.num = some p) : False := by
  subst e
  cases a <;> first | (cases hp; done) | (cases h; done)

mutual
theorem Term.Prec.trans : ∀ (v : Term) {u w : Term},
    Term.Prec rank u v → Term.Prec rank v w → Term.Prec rank u w
  | .var _, _, _, h, _ => by cases h with | head _ h _ => cases h
  | .const a, u, w, h, h' => by
    cases h with
    | num h₁ h₂ hl =>
      cases h' with
      | num h₃ h₄ hl' =>
        rw [h₂] at h₃; cases h₃
        exact .num h₁ h₄ (Std.lt_trans hl hl')
      | str _ => cases h₂
      | head h₃ _ _ => exact (Const.num_none_of_sym h₃ rfl h₂).elim
    | str hl =>
      cases h' with
      | num h₃ _ _ => cases h₃
      | str hl' => exact .str (Std.lt_trans hl hl')
      | head h₃ _ _ => cases h₃
    | head h₁ h₂ hl =>
      cases h' with
      | num h₃ _ _ => exact (Const.num_none_of_sym h₂ rfl h₃).elim
      | str _ => cases h₂
      | head h₃ h₄ hl' =>
        rw [h₂] at h₃; cases h₃
        exact .head h₁ h₄ (Nat.lt_trans hl hl')
  | .con g vs, u, w, h, h' => by
    cases h with
    | head h₁ h₂ hl =>
      cases h' with
      | head h₃ h₄ hl' =>
        rw [h₂] at h₃; cases h₃
        exact .head h₁ h₄ (Nat.lt_trans hl hl')
      | args hl' => cases h₂; exact .head h₁ rfl hl
    | args hl =>
      cases h' with
      | head h₃ h₄ hl' => cases h₃; exact .head rfl h₄ hl'
      | args hl' => exact .args (Term.PrecL.trans vs hl hl')
  | .name _, _, _, h, _ => by cases h with | head _ h _ => cases h
  | .setv vs, u, w, h, h' => by
    cases h with
    | head _ h₂ _ => cases h₂
    | setv hl =>
      cases h' with
      | head h₃ _ _ => cases h₃
      | setv hl' => exact .setv (Term.PrecL.trans vs hl hl')
theorem Term.PrecL.trans : ∀ (vs : List Term) {us ws : List Term},
    Term.PrecL rank us vs → Term.PrecL rank vs ws → Term.PrecL rank us ws
  | [], _, _, h, _ => by cases h
  | v :: vs, us, ws, h, h' => by
    cases h with
    | nil => cases h' <;> exact .nil
    | head h =>
      cases h' with
      | head h' => exact .head (Term.Prec.trans v h h')
      | tail _ => exact .head h
    | tail h =>
      cases h' with
      | head h' => exact .head h'
      | tail h' => exact .tail (Term.PrecL.trans vs h h')
end

/-- `rank` numbers the declarations as §1.2 reads them: two different alternatives of one data
declaration have different numbers, and no symbol is both a constant and a constructor. -/
structure Decls.RankOk (D : Decls) (rank : Sym → Nat) : Prop where
  consts : ∀ a b δ, D.constOf a = some δ → D.constOf b = some δ → rank a = rank b → a = b
  cons : ∀ g g' δ τs τs', D.conSig g = some (τs, δ) → D.conSig g' = some (τs', δ) →
    rank g = rank g' → g = g'
  mixed : ∀ a g δ τs, D.constOf a = some δ → D.conSig g = some (τs, δ) → rank a ≠ rank g

theorem Rat.lt_trichotomy' (p q : Rat) : p = q ∨ p < q ∨ q < p := by
  by_cases h₁ : p ≤ q
  · by_cases h₂ : q ≤ p
    · exact .inl (Rat.le_antisymm h₁ h₂)
    · exact .inr (.inl (Rat.not_le.mp h₂))
  · exact .inr (.inr (Rat.not_le.mp h₁))

theorem Term.prec_of_rank {v w : Term} {g g' : Sym} (hv : v.headSym = some g)
    (hw : w.headSym = some g') (h : rank g ≠ rank g') :
    Term.Prec rank v w ∨ Term.Prec rank w v := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact .inl (.head hv hw h)
  · exact .inr (.head hw hv h)

theorem Term.prec_of_num {a b : Const} {p q : Rat} (ha : a.num = some p) (hb : b.num = some q)
    (h : p ≠ q) : Term.Prec rank (.const a) (.const b) ∨ Term.Prec rank (.const b) (.const a) := by
  rcases Rat.lt_trichotomy' p q with e | h' | h'
  · exact absurd e h
  · exact .inl (.num ha hb h')
  · exact .inr (.num hb ha h')

variable {D : Decls}

/-- Two values of one type are equal or comparable, for constants. -/
theorem Term.Prec.total_const (hr : D.RankOk rank) {a b : Const} {τ : Ty}
    (ha : D.ConstTy a τ) (hb : D.ConstTy b τ) :
    Term.const a = .const b ∨ Term.Prec rank (.const a) (.const b) ∨
      Term.Prec rank (.const b) (.const a) := by
  have key : ∀ {p q : Rat}, a.num = some p → b.num = some q → (p = q → a = b) →
      Term.const a = .const b ∨ Term.Prec rank (.const a) (.const b) ∨
        Term.Prec rank (.const b) (.const a) := by
    intro p q h₁ h₂ he
    by_cases e : p = q
    · exact .inl (by rw [he e])
    · exact .inr (Term.prec_of_num h₁ h₂ e)
  cases ha with
  | int => cases hb with | int => exact key rfl rfl (fun e => by rw [Rat.intCast_inj.mp e])
  | intRat =>
    cases hb with
    | intRat => exact key rfl rfl (fun e => by rw [Rat.intCast_inj.mp e])
    | rat hq => exact key rfl rfl (fun e => absurd (by rw [← e]; exact Rat.den_intCast _) hq)
  | rat hq =>
    cases hb with
    | intRat => exact key rfl rfl (fun e => absurd (by rw [e]; exact Rat.den_intCast _) hq)
    | rat _ => exact key rfl rfl (fun e => by rw [e])
  | @str s =>
    cases hb with
    | @str s' =>
      by_cases h₁ : s < s'
      · exact .inr (.inl (.str h₁))
      · by_cases h₂ : s' < s
        · exact .inr (.inr (.str h₂))
        · exact .inl (by
            rw [Std.le_antisymm (Std.not_lt.mp h₂) (Std.not_lt.mp h₁)])
  | @sym a δ _ _ hc _ _ _ =>
    cases hb with
    | @sym b _ _ _ hc' _ _ _ =>
      by_cases e : rank a = rank b
      · exact .inl (by rw [hr.consts a b _ hc hc' e])
      · exact .inr (Term.prec_of_rank rfl rfl e)

mutual
/-- **Two values of one type are equal or comparable.** -/
theorem Term.Prec.total (hr : D.RankOk rank) : ∀ (v w : Term) (τ : Ty),
    HasTy D NCtx.empty Ctx.empty v τ → HasTy D NCtx.empty Ctx.empty w τ →
      v = w ∨ Term.Prec rank v w ∨ Term.Prec rank w v
  | .var x, _, _, hv, _ => by cases hv with | var h => cases h
  | .name n, _, _, hv, _ => by
    cases hv with
    | chan h => cases h
    | fut h => cases h
    | sndEnd h => cases h
    | rcvEnd h => cases h
  | .const a, w, τ, hv, hw => by
    cases hv with
    | const ha =>
      cases hw with
      | var h => cases h
      | const hb => exact Term.Prec.total_const hr ha hb
      | con hc _ _ =>
        obtain ⟨τs, _, hg, _⟩ := hc
        cases ha with
        | sym hc' _ _ _ => exact .inr (Term.prec_of_rank rfl rfl (hr.mixed _ _ _ _ hc' hg))
      | chan h => cases h
      | fut h => cases h
      | sndEnd h => cases h
      | rcvEnd h => cases h
      | set _ _ => cases ha
  | .con g vs, w, τ, hv, hw => by
    cases hv with
    | con hc hl ha =>
      cases hw with
      | var h => cases h
      | const hb =>
        obtain ⟨τs, _, hg, _⟩ := hc
        cases hb with
        | sym hc' _ _ _ =>
          exact .inr (Term.prec_of_rank rfl rfl (Ne.symm (hr.mixed _ _ _ _ hc' hg)))
      | @con _ g' ws _ _ _ hc' hl' ha' =>
        obtain ⟨τs, πs, hg, hd, _, _, rfl⟩ := hc
        obtain ⟨τs', πs', hg', hd', _, _, rfl⟩ := hc'
        by_cases e : rank g = rank g'
        · have eg := hr.cons g g' _ _ _ hg hg' e
          subst eg
          rw [hg] at hg'; cases hg'
          rw [hd] at hd'; cases hd'
          rcases Term.PrecL.total hr vs ws _ hl hl' ha ha' with e | h | h
          · exact .inl (by rw [e])
          · exact .inr (.inl (.args h))
          · exact .inr (.inr (.args h))
        · exact .inr (Term.prec_of_rank rfl rfl e)
  | .setv vs, w, τ, hv, hw => by
    cases hv with
    | set hvs _ =>
      cases hw with
      | var h => cases h
      | const hb => cases hb
      | set hws _ =>
        rcases Term.PrecL.totalS hr vs _ _ hvs hws with e | h | h
        · exact .inl (by rw [e])
        · exact .inr (.inl (.setv h))
        · exact .inr (.inr (.setv h))
theorem Term.PrecL.total (hr : D.RankOk rank) : ∀ (vs ws : List Term) (τs : List Ty),
    vs.length = τs.length → ws.length = τs.length →
    (∀ p, p ∈ vs.zip τs → HasTy D NCtx.empty Ctx.empty p.1 p.2) →
    (∀ p, p ∈ ws.zip τs → HasTy D NCtx.empty Ctx.empty p.1 p.2) →
      vs = ws ∨ Term.PrecL rank vs ws ∨ Term.PrecL rank ws vs
  | [], [], _, _, _, _, _ => .inl rfl
  | [], _ :: _, _, _, _, _, _ => .inr (.inl .nil)
  | _ :: _, [], _, _, _, _, _ => .inr (.inr .nil)
  | v :: vs, w :: ws, [], h, _, _, _ => by cases h
  | v :: vs, w :: ws, τ :: τs, h₁, h₂, hv, hw => by
    rcases Term.Prec.total hr v w τ (hv (v, τ) List.mem_cons_self)
      (hw (w, τ) List.mem_cons_self) with e | h | h
    · subst e
      rcases Term.PrecL.total hr vs ws τs (Nat.succ.inj h₁) (Nat.succ.inj h₂)
        (fun p hp => hv p (List.mem_cons_of_mem _ hp))
        (fun p hp => hw p (List.mem_cons_of_mem _ hp)) with e | h | h
      · exact .inl (by rw [e])
      · exact .inr (.inl (.tail h))
      · exact .inr (.inr (.tail h))
    · exact .inr (.inl (.head h))
    · exact .inr (.inr (.head h))
theorem Term.PrecL.totalS (hr : D.RankOk rank) : ∀ (vs ws : List Term) (τ : Ty),
    (∀ v, v ∈ vs → HasTy D NCtx.empty Ctx.empty v τ) →
    (∀ v, v ∈ ws → HasTy D NCtx.empty Ctx.empty v τ) →
      vs = ws ∨ Term.PrecL rank vs ws ∨ Term.PrecL rank ws vs
  | [], [], _, _, _ => .inl rfl
  | [], _ :: _, _, _, _ => .inr (.inl .nil)
  | _ :: _, [], _, _, _ => .inr (.inr .nil)
  | v :: vs, w :: ws, τ, hv, hw => by
    rcases Term.Prec.total hr v w τ (hv v List.mem_cons_self) (hw w List.mem_cons_self)
      with e | h | h
    · subst e
      rcases Term.PrecL.totalS hr vs ws τ (fun p hp => hv p (List.mem_cons_of_mem _ hp))
        (fun p hp => hw p (List.mem_cons_of_mem _ hp)) with e | h | h
      · exact .inl (by rw [e])
      · exact .inr (.inl (.tail h))
      · exact .inr (.inr (.tail h))
    · exact .inr (.inl (.head h))
    · exact .inr (.inr (.head h))
end

end Prec

/-- **The order that §1.2 defines is a strict total order on the values of each type**: a program
whose order is that one satisfies `Program.OrderOk`. -/
theorem orderOk_of_prec {P : Program} {rank : Sym → Nat} (hr : P.D.RankOk rank)
    (h : ∀ v w, P.lt v w ↔ Term.Prec rank v w) : P.OrderOk := fun τ =>
  { irrefl := fun v _ hl => Term.Prec.irrefl v ((h v v).mp hl)
    trans := fun u v w _ _ _ h₁ h₂ =>
      (h u w).mpr (Term.Prec.trans v ((h u v).mp h₁) ((h v w).mp h₂))
    total := fun v w hv hw hne =>
      ((Term.Prec.total hr v w τ hv hw).resolve_left hne).imp (h v w).mpr (h w v).mpr }

end StreamLog
