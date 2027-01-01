/-
Explores every run of a program with the steps that are proven, and compares what the runs show with what the explorer of the Rust
reference machine has found.

    lowering explored conformance .claude/skills 300 1 > explored.jsonl
    lake build Reader && lake env lean --run Run/Explore.lean explored.jsonl

Each line of the file is a program in the neutral form (`experiments/lowering/FORMAT.md`) with every trace that it may show. This program
tries every choice in every state. What it finds is allowed by the specification: each path is a run of `stepF` (`StreamLog.checkTrace_sound`),
and where a path ends, `endsF` has said so. Not proven is that it finds everything: that `stepF` misses no step but for the names
of new things, and that states with the same `key` go on alike.
-/
import Reader
import StreamLog.Explore13
import Std.Data.HashSet

open StreamLog
open Lean (Json)

/-! ### A state as a text, up to the numbers of names, variables, tasks and groups -/

/-- What has a number already. -/
structure Seen where
  out : Array String := #[]
  /-- The names of channels and futures, all tasks together. -/
  names : List (Nat × Nat) := []
  /-- The names that are bound where the writer is. -/
  bound : List (Nat × Nat) := []
  binders : Nat := 0
  /-- The variables of the task at hand. -/
  vars : List (Nat × Nat) := []
  /-- Names whose future or channel is still to be written. -/
  todo : List Name := []
  /-- The numbers of the variables of each task that is written. -/
  tasks : List (Ident × List (Nat × Nat)) := []

abbrev Write := StateM Seen

def put (s : String) : Write Unit := modify fun w => { w with out := w.out.push s }

/-- Channels of the host keep their number, which is negative here; they have no mailbox of ours. -/
def name (isExt : Name → Bool) (n : Name) : Write Unit := do
  if isExt n then put s!"e{n} " else
  let w ← get
  match w.bound.lookup n with
  | some k => put s!"b{k} "
  | none =>
    match w.names.lookup n with
    | some k => put s!"n{k} "
    | none =>
      let k := w.names.length
      modify fun w => { w with names := (n, k) :: w.names, todo := n :: w.todo }
      put s!"n{k} "

def variable_' (x : Var) : Write Unit := do
  let w ← get
  match w.vars.lookup x with
  | some k => put s!"v{k} "
  | none => modify (fun w => { w with vars := (x, w.vars.length) :: w.vars }); put s!"v{w.vars.length} "

partial def termK (e : Name → Bool) : Term → Write Unit
  | .var x => variable_' x
  | .const a => put s!"{repr a} "
  | .con g ts => do put s!"{g}("; ts.forM (termK e); put ")"
  | .name n => name e n
  | .setv ts => do put "set("; ts.forM (termK e); put ")"

def predK : PredSym → Write Unit
  | .builtin b => put s!"{b} "
  | .user r => put s!"'{r.sym} "

def capK (e : Name → Bool) : Cap → Write Unit
  | .fut n => do put "!"; name e n
  | .pvar y => do put "!"; variable_' y

def actualK (e : Name → Bool) : Actual → Write Unit
  | .tm t => termK e t
  | .cap w => capK e w

partial def goalK (e : Name → Bool) : Goal → Write Unit
  | .nil => put "."
  | .unify t u G => do put "="; termK e t; termK e u; goalK e G
  | .call p ts G => do put "?"; predK p; ts.forM (termK e); goalK e G
  | .ex x _ G => do put "ex"; variable_' x; goalK e G
  | .neg p ts G => do put "not"; predK p; ts.forM (termK e); goalK e G
  | .agg k d zs p ts G => do put s!"agg{repr k}"; termK e d; zs.forM (fun z => variable_' z.1); predK p; ts.forM (termK e); goalK e G

def actionK (e : Name → Bool) : Action → Write Unit
  | .send k t => do put "send"; termK e k; termK e t
  | .recv k x => do put "recv"; termK e k; variable_' x
  | .unify t u => do put "="; termK e t; termK e u
  | .bind w t => do put "bind"; capK e w; termK e t
  | .wait k x => do put "wait"; termK e k; variable_' x
  | .call q as => do put s!"call {q.sym} "; as.forM (actualK e)
  | .spawn q as => do put s!"spawn {q.sym} "; as.forM (actualK e)
  | .once p ts => do put "once"; predK p; ts.forM (termK e)
  | .all kd d t p ts => do put s!"{repr kd}"; termK e d; termK e t; predK p; ts.forM (termK e)
  | .sendc k t ws => do put "send"; termK e k; termK e t; ws.forM (capK e)
  | .group w q as => do put "group"; capK e w; put s!"{q.sym} "; as.forM (actualK e)

/-- With the names bound for what is written within. -/
def within (ns : List Name) (m : Write Unit) : Write Unit := do
  let w ← get
  set { w with bound := (ns.zip (List.range ns.length)).map (fun (p : Nat × Nat) => (p.1, w.binders + p.2)) ++ w.bound, binders := w.binders + ns.length }
  m
  modify fun v => { v with bound := w.bound }

partial def procK (e : Name → Bool) : Proc → Write Unit
  | .nil => put "0"
  | .act a P => do actionK e a; put ";"; procK e P
  | .ite p ts P Q => do put "if"; predK p; ts.forM (termK e); put "{"; procK e P; put "}{"; procK e Q; put "}"
  | .par P Q => do put "{"; procK e P; put "|"; procK e Q; put "}"
  | .newc c _ κ P => do put s!"newc{κ} "; within [c] (procK e P)
  | .newf φ _ P => do put "newf "; within [φ] (procK e P)
  | .ex x _ P => do put "ex"; variable_' x; procK e P
  | .recvc k x ys P => do put "recv"; termK e k; variable_' x; ys.forM variable_'; put ";"; procK e P
  | .on k x ys P Q => do put "on"; termK e k; variable_' x; ys.forM variable_'; put "{"; procK e P; put "}{"; procK e Q; put "}"
  | .newce c cp cm _ κ P => do put s!"newce{κ} "; within [c, cp, cm] (procK e P)

def statusK (e : Name → Bool) : Status → Write Unit
  | .run => put "run"
  | .srch Ξ A => do
      put "search"
      Ξ.forM (fun b => do put "<"; b.1.forM (termK e); put ":"; goalK e b.2; put ">")
      put "/"; A.forM (termK e)
  | .waitf n => do put "waitf"; name e n
  | .waitc n => do put "waitc"; name e n
  | .blk n => do put "blk"; name e n

/-- The entries that count, by their number. -/
def sorted {α : Type} (l : List (Nat × α)) : List (Nat × α) :=
  (l.map Prod.fst).eraseDups.mergeSort (· ≤ ·) |>.filterMap (fun i => (l.lookup i).map (fun a => (i, a)))

/-- Writes what the names mean that were met, and the names met in that, until there are no more. -/
def drain (e : Name → Bool) (S : FState) : Write Unit := do
  let mut fuel := 100000
  while fuel > 0 do
    fuel := fuel - 1
    match (← get).todo with
    | [] => fuel := 0
    | n :: rest =>
      modify fun w => { w with todo := rest, vars := [] }
      match S.Φ.lookup n with
      | some .unbound => put "\nfuture "; name e n; put "unbound"
      | some (.val v) => put "\nfuture "; name e n; termK e v
      | some (.err x) => put "\nfuture "; name e n; put s!"{repr x}"
      | none => pure ()
      match S.M.lookup n with
      | some b =>
        put "\nchannel "; name e n; put s!"{b.κ} {repr b.mark} "
        match b.ends with
        | some (p, m) => name e p; name e m
        | none => pure ()
        for m in b.q do put "<"; termK e m.v; m.caps.forM (name e); put ">"
      | none =>
        -- An end of a channel stands for the channel.
        for (c, b) in S.M do
          match b.ends with
          | some (p, m) => if p == n || m == n then put "\nend "; name e n; name e c
          | none => pure ()

/-- The state as a text. Names, variables, tasks and groups have the numbers in which they come, so states that differ only in them have the
same text. What nobody can reach is left out. Beside it the numbers. -/
def key (e : Name → Bool) (S : FState) : String × Seen :=
  let groups := sorted S.G
  let group (g : Option GName) : String := match g with
    | some g => s!"g{groups.findIdx (fun p => p.1 == g)} "
    | none => "- "
  let write : Write Unit := do
    for (i, t) in sorted S.T do
      modify fun w => { w with vars := [] }
      put s!"\ntask {group (S.grp.lookup i)}"
      statusK e t.st
      put " "
      procK e t.proc
      modify fun w => { w with tasks := (i, w.vars) :: w.tasks }
    for (_, g) in groups do
      put s!"\ngroup {group g.parent}{repr g.mark} "
      name e g.cap
    drain e S
  let w := (write.run {}).2
  ("".intercalate w.out.toList, w)

/-! ### The maps between two states with the same text -/

/-- The first numbers of two lists, where the second ones are the same. -/
def joined (a b : List (Nat × Nat)) : List (Nat × Nat) :=
  a.filterMap (fun (x, k) => (b.find? (fun q => q.2 == k)).map (fun q => (x, q.1)))

/-- What is left of the stores, which nobody can reach: a text for each entry, in which the names have the numbers that they have. -/
def leftovers (e : Name → Bool) (S : FState) (w : Seen) : List (Name × String) :=
  let text (m : Write Unit) : String := "".intercalate (m.run { names := w.names }).2.out.toList
  let futures := (sorted S.Φ).filter (fun (n, _) => (w.names.lookup n).isNone) |>.map (fun (n, f) => (n, match f with
    | .unbound => "f"
    | .val v => "f" ++ text (termK e v)
    | .err x => s!"f{repr x}"))
  let channels := (sorted S.M).filter (fun (n, _) => (w.names.lookup n).isNone) |>.map (fun (n, b) =>
    (n, s!"c{b.κ} {repr b.mark} {b.ends.isSome}" ++ "".intercalate (b.q.map (fun m => "<" ++ text (do termK e m.v; m.caps.forM (name e)) ++ ">"))))
  (futures ++ channels).mergeSort (fun a b => a.2 < b.2 || (a.2 == b.2 && a.1 ≤ b.1))

/-- The text by which a state is known: with what nobody can reach, since `tracesF` compares that, too. What a value names of it gets its
number there. -/
def known (e : Name → Bool) (S : FState) : String × Seen :=
  let (text, w) := key e S
  let rest : Write Unit := do
    for (n, _) in leftovers e S w do
      if ((← get).names.lookup n).isNone then
        modify fun w => { w with vars := [] }
        put "\nleft "
        name e n
        drain e S
  let w' := (rest.run { w with out := #[] }).2
  (text ++ "".intercalate w'.out.toList, w')

/-- Maps from `S` to `S'`, if their texts are the same. Nobody relies on them: `tracesF` compares. -/
def guide (S S' : FState) (w w' : Seen) : Guide :=
  let names := joined w.names w'.names
  let tasks := (sorted S.T).zip (sorted S'.T)
  let groups := ((sorted S.G).zip (sorted S'.G)).map (fun (a, b) => (a.1, b.1))
  { d := ⟨Ren.ofPairs (tasks.map (fun (a, b) => (a.1, b.1))), Ren.ofPairs groups, Ren.ofPairs names⟩
    task := tasks.map (fun (a, b) =>
      let ρ := Ren.ofPairs (joined ((w.tasks.lookup a.1).getD []) ((w'.tasks.lookup b.1).getD []))
      let free := a.2.proc.fn
      let β := Ren.ofPairs (names.filter (fun p => free.contains p.1) ++ a.2.proc.bn.zip b.2.proc.bn)
      (a.1, ρ, β, match a.2.st with | .srch Ξ _ => Ξ.map (fun _ => ρ) | _ => [])) }

/-! ### Every run -/

structure Found where
  states : Nat := 1
  steps : Nat := 0
  complete : Bool := true
  /-- What is handed over to `tracesF`. -/
  origins : Array (Nat × Choice) := #[]
  edges : Std.HashMap (Nat × Ident × Bool) Edge := {}

/-- Explores the program: each state once with each trace that leads to it. -/
def explore (P : Program) (σ : Setting) (isExt : Name → Bool) (P₀ : Proc) (most : Nat) : Found := Id.run do
  let mut found : Found := {}
  let first := FState.initial P₀
  let k₀ := known isExt first
  let mut seen : Std.HashMap String Nat := Std.HashMap.ofList [(s!"\n{k₀.1}", 0)]
  let mut nodes : Array (FState × String × Seen) := #[(first, "", k₀.2)]
  let mut next := 0
  while next < nodes.size do
    let some (S, trace, _) := nodes[next]? | break
    let at_ := next
    next := next + 1
    if S.endsF.isSome then continue
    if nodes.size ≥ most then
      return { found with complete := false }
    for i in (S.T.map Prod.fst).eraseDups do
      for gone in [false, true] do
        if let some (ℓ, S') := stepF P σ S { task := i, gone } then
          let trace' := if ℓ.visible then s!"{trace}{shown ℓ} " else trace
          let (text, w) := known isExt S'
          let k := s!"{trace'}\n{text}"
          found := { found with steps := found.steps + 1 }
          match seen.get? k with
          | some m =>
            if let some (V, _, w') := nodes[m]? then
              found := { found with edges := found.edges.insert (at_, i, gone) ⟨m, guide S' V w w'⟩ }
          | none =>
            seen := seen.insert k nodes.size
            found := { found with
              states := found.states + 1
              origins := found.origins.push (at_, { task := i, gone })
              edges := found.edges.insert (at_, i, gone) ⟨nodes.size, guide S' S' w w⟩ }
            nodes := nodes.push (S', trace', w)
  return found

/-- Why an atlas is not accepted: the first place, for the reader of the output. -/
def whyOpen (P : Program) (σ : Setting) (exts : List Name) (P₀ : Proc) (A : Atlas) : String := Id.run do
  match chartF P σ A.origins #[(FState.initial P₀, [])] with
  | none => return "the states cannot be computed again"
  | some l =>
    for k in List.range l.size do
      let some (S, T) := l[k]? | continue
      let some R := S.reachF | return s!"state {k}: what is reachable is not known"
      for (i, t) in S.T do
        if (S.T.lookup i).isNone then continue
        if !tameB P.D t then return s!"a negated call or an aggregate gets a name that the run has made"
        if coveredF P σ [] exts l (A.edge k i) S R T i t then continue
        match stepF P σ S { task := i } with
        | none => return s!"a task has no step and does not sleep: an input, or a limit"
        | some r =>
          match A.edge k i false with
          | none => return "no edge"
          | some e =>
            let some (V, _) := l[e.to]? | return "no such state"
            let g := e.guide
            let parts := [("ext", exts.all (fun n => decide (g.d.ν.f n = n))), ("futures", storeAlike g.d.ν (FutVal.ren g.d.ν) r.2.Φ V.Φ),
              ("channels", storeAlike g.d.ν (MBox.ren g.d.ν) r.2.M V.M), ("groups", storeAlike g.d.γ (GEntry.ren g.d.γ g.d.ν) r.2.G V.G)]
            let bad := (parts.filter (fun p => !p.2)).map Prod.fst
            return s!"two states are not seen to be the same: {if bad.isEmpty then ["tasks"] else bad}"
    return "all states are in order"

/-- What is known of a program after it. -/
inductive Verdict where
  /-- the traces that it has, all of them, by `tracesF` -/
  | exact (traces : List String)
  | tooLarge
  /-- `tracesF` does not accept the atlas -/
  | open_ (why : String)

def line (l : String) : Except String (String × Found × Verdict × List String) := do
  let j ← Json.parse l
  let id ← j.getObjValAs? String "id"
  let most := 4 * (← j.getObjValAs? Nat "states") + 1000
  let all : Read (String × Found × Verdict × List String) := do
    let src ← source (← field j "program")
    let traces ← (← items j "traces").toList.mapM (fun t => do
      let ls ← (← items t "trace").toList.mapM label
      return "".intercalate (ls.map (fun l => s!"{shown l} ")) ++ shown (← ending t).label)
    let low := (← get).size
    let σ := standard src.program src.constructors src.rank src.clauses 5000 6 (okValue src.program.D src.constructors) src.level low
    let isExt := fun n => (src.program.D.ext n).isSome
    let found := explore src.program σ isExt src.main most
    if !found.complete then return (id, found, .tooLarge, [])
    let exts := (List.range low).filter isExt
    let atlas : Atlas := ⟨found.origins.toList, fun k i gone => found.edges.get? (k, i, gone)⟩
    match tracesF src.program σ src.main [] exts atlas with
    | none => return (id, found, .open_ (whyOpen src.program σ exts src.main atlas), [])
    | some Ts =>
      let here := (Ts.map (fun (T, e) => "".intercalate (T.map (fun l => s!"{shown l} ")) ++ shown e.label)).eraseDups
      let missing := traces.filter (fun t => t ∉ here)
      let more := here.filter (fun t => t ∉ traces)
      return (id, found, .exact here, missing.map (fun t => s!"{id}: not allowed, but found by Rust: {t}") ++
        more.map (fun t => s!"{id}: allowed, but not found by Rust: {t}"))
  return (← all #[]).1

def main (args : List String) : IO UInt32 := do
  let mut programs := 0
  let mut traces := 0
  let mut states := 0
  let mut steps := 0
  let mut wrong := 0
  let mut unread := 0
  let mut large := 0
  let mut undecided := 0
  for l in ← IO.FS.lines (args.headD "explored.jsonl") do
    match line l with
    | .error e => IO.println s!"not read: {e}: {l.take 200}"; unread := unread + 1
    | .ok (id, f, v, why) =>
      for w in why do IO.println w
      programs := programs + 1
      states := states + f.states
      steps := steps + f.steps
      match v with
      | .exact Ts => traces := traces + Ts.length
      | .tooLarge => large := large + 1; IO.println s!"{id}: too many states"
      | .open_ why => undecided := undecided + 1; IO.println s!"{id}: not decided, with {f.states} states: {why}"
      if !why.isEmpty then wrong := wrong + 1
  IO.println s!"{programs} programs, with {states} states and {steps} steps: {programs - large - undecided} decided, with exactly {traces} traces; {wrong} with a difference; {large} too large; {undecided} not decided; {unread} lines not read"
  return if wrong = 0 ∧ unread = 0 ∧ programs > large + undecided then 0 else 1
