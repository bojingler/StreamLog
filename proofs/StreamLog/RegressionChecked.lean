/-
StreamLog v0.13.16: **the assumptions of the theorems on traces can be met**, by a program whose initial process calls something.

In `1.0.0-beta.30` and `1.0.0-beta.31` they could not: one assumption of `traces_exact` wanted the instance at every call of the initial
process closed, and another wanted it to leave all type parameters alone but the listed ones (`never_both`). So the theorem was true of such a
program and said nothing. Here is a program with a polymorphic procedure, a search and a negated call, and the kernel computes that
`Written.checked` says yes (`checked_yes`); so every theorem speaks of it.

    proc say : +list(α) × +int      say(l, n) :- if empty(l) then out!n . 0 else 0
    pred empty : +list(α)           empty(l) :- l = nil . 0
    pred full : +list(α)            full(l) :- ¬empty(l) . 0
    main = say(cons(7, nil), 1) . if full(cons(7, nil)) then out!2 . 0 else 0
-/
import StreamLog.Checked

namespace StreamLog.RChecked

/-- The assumption as it was. -/
def OnBefore (ps : List TParam) (σ : Inst) : Prop := ∀ π, π ∉ ps → σ π = .param π

theorem exists_fresh (ps : List TParam) : ∃ π : TParam, π ∉ ps := by
  refine ⟨⟨(ps.map TParam.id).foldr max 0 + 1, false⟩, fun hm => ?_⟩
  have key : ∀ (l : List Nat) (n : Nat), n ∈ l → n ≤ l.foldr max 0 := by
    intro l n hn
    induction l with
    | nil => cases hn
    | cons a l ih =>
      rcases List.mem_cons.mp hn with rfl | hn
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih hn) (Nat.le_max_right _ _)
  have := key _ _ (List.mem_map_of_mem (f := TParam.id) hm)
  simp only at this; omega

/-- **No instance is closed and leaves all parameters alone but some.** -/
theorem never_both {ps : List TParam} {σ : Inst} (hc : σ.Closed) (ho : OnBefore ps σ) : False := by
  obtain ⟨π, hπ⟩ := exists_fresh ps
  have := hc π
  rw [ho π hπ] at this
  cases this

def α : TParam := ⟨0, false⟩
def β : TParam := ⟨1, false⟩
def listOf (τ : Ty) : Ty := .data "list" [τ]

/-- The instance `α ↦ α` in a clause, and `α ↦ int` in the initial process. -/
def same : Inst := .param
def atInt : Inst := fun _ => .base .int

def full : List Term := [.con "cons" [.const (.int 7), .const (.sym "nil")]]

/-- The program; channel `0` is `out`. -/
def W : Written where
  datas := [("list", [α]), ("std::error", []), ("std::outcome", [])]
  consts := [("nil", "list")]
  cons := [("cons", [.param α, listOf (.param α)], "list"), ("std::fail", [], "std::error"), ("std::poisoned", [.data "std::error" []], "std::error"),
    ("std::closed", [], "std::error"), ("std::dropped", [], "std::error"), ("std::aborted", [], "std::error"), ("std::done", [], "std::outcome"),
    ("std::failed", [.data "std::error" []], "std::outcome")]
  ranks := [("nil", 0), ("cons", 1), ("std::fail", 0), ("std::poisoned", 1), ("std::closed", 2), ("std::dropped", 3), ("std::aborted", 4),
    ("std::done", 0), ("std::failed", 1)]
  ext := [(0, .ch (.base .int))]
  sigs := [("empty", [(.inp, listOf (.param α))]), ("full", [(.inp, listOf (.param α))])]
  clauses := [("empty", [([0], .unify (.var 0) (.const (.sym "nil")) .nil)]), ("full", [([0], .neg (.user ⟨"empty", same⟩) [.var 0] .nil)])]
  procs := [("say", [.val .inp (listOf (.param α)), .val .inp (.base .int)], [0, 1],
    .ite (.user ⟨"empty", same⟩) [.var 0] (.act (.sendc (.name 0) (.var 1) []) .nil) .nil)]
  main := .act (.call ⟨"say", atInt⟩ (full.map .tm ++ [.tm (.const (.int 1))]))
    (.ite (.user ⟨"full", atInt⟩) full (.act (.sendc (.name 0) (.const (.int 2)) []) .nil) .nil)
  ps := [α]
  levels := [("empty", 0), ("full", 1)]
  groups := [("empty", 0), ("full", 1)]
  bulk := []

/-- **The check says yes**, computed by the kernel. -/
theorem checked_yes : W.checked = true := by decide +kernel

/-- So the program satisfies every hypothesis of §4, and its initial process, which calls something, is well-typed with closed instances, all
parameters but the listed one at `int`. -/
theorem all_together : W.program.Standing13 W.cls W.level ∧
    (Typed W.decls VSet.empty Ctx.empty W.decls.ext PCtx.empty W.start ∧ W.start.TClosed ∧ W.start.ValInst) ∧
    W.program.InstOn W.cls W.ps ∧ refsOn W.ps W.start.refs ∧ W.start.refs.length = 2 :=
  ⟨Written.standing checked_yes, Written.start_ok checked_yes, Written.instOn, Written.start_on, rfl⟩

/-- A program that is not well-typed gets a no: the same one with a text where a number has to stand. -/
def wrong : Written := { W with main := .act (.call ⟨"say", atInt⟩ (full.map .tm ++ [.tm (.const (.str "1"))])) .nil }

theorem wrong_no : wrong.checked = false := by decide +kernel

end StreamLog.RChecked
