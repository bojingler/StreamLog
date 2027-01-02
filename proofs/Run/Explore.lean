/-
Explores every run of a program with the steps that are proven, and compares what the runs show with what the explorer of the Rust
reference machine has found.

    lowering explored conformance .claude/skills 300 1 > explored.jsonl
    lake build Reader && lake env lean --run Run/Explore.lean explored.jsonl

`lowering whole <program>` writes such a line for a program of your own, and its traces in words.

Each line of the file is a program in the neutral form (`experiments/lowering/FORMAT.md`) with every trace that it may show for the inputs
that stand beside it. This program tries every choice in every state, and hands what it finds to `tracesF`, which computes all of it anew. If
`tracesF` accepts it, the traces are exactly those that the specification allows (`StreamLog.fed_exact`, `StreamLog.traces_exact`). Nobody
relies on what stands here: on the numbers by which states are known, and on the maps between two of them.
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
  origins : Array (Nat × Option Choice) := #[]
  edges : Std.HashMap (Nat × Ident × Bool) Edge := {}
  skips : Std.HashMap Nat Edge := {}

def Found.atlas (f : Found) : Atlas := ⟨f.origins.toList, fun k i gone => f.edges.get? (k, i, gone), fun k => f.skips.get? k⟩

def shownAll (T : List Label13) : String := "".intercalate (T.map (fun l => s!"{shown l} "))

/-- Explores the program: each state once with each trace that leads to it, and with the values that are still to come. -/
def explore (P : Program) (σ : Setting) (early : Bool) (isExt : Name → Bool) (P₀ : Proc) (w : List (Name × Term)) (most : Nat) : Found := Id.run do
  let text (N : Spot) : String × Seen :=
    let (text, w) := known isExt N.state
    (s!"{shownAll N.shown}\n{N.left.length}\n{text}", w)
  let mut found : Found := {}
  let first : Spot := ⟨FState.initial P₀, [], w⟩
  let k₀ := text first
  let mut seen : Std.HashMap String Nat := Std.HashMap.ofList [(k₀.1, 0)]
  let mut nodes : Array (Spot × Seen) := #[(first, k₀.2)]
  let mut next := 0
  while next < nodes.size do
    let some (N, _) := nodes[next]? | break
    let at_ := next
    next := next + 1
    if nodes.size ≥ most then
      return { found with complete := false }
    -- The choices of each task; a task that listens takes the next value, if it is for it.
    let mut ways : List (Option (Ident × Bool) × Option Choice) := [(none, none)]
    for i in (N.state.T.map Prod.fst).eraseDups do
      match N.state.T.lookup i with
      | none => pure ()
      | some t =>
        match N.state.listens P.D i t, N.left with
        | some c, (c', v) :: _ => if c = c' then ways := (some (i, false), some { task := i, input := some v }) :: ways
        | some _, [] => pure ()
        | none, _ => ways := (some (i, false), some { task := i }) :: (some (i, true), some { task := i, gone := true }) :: ways
    for (from_, way) in ways do
      if let some N' := N.nextF P σ early way then
        let (k, w) := text N'
        found := { found with steps := found.steps + 1 }
        let add (f : Found) (e : Edge) : Found := match from_ with
          | some (i, gone) => { f with edges := f.edges.insert (at_, i, gone) e }
          | none => { f with skips := f.skips.insert at_ e }
        match seen.get? k with
        | some m => if let some (V, w') := nodes[m]? then found := add found ⟨m, guide N'.state V.state w w'⟩
        | none =>
          seen := seen.insert k nodes.size
          found := add { found with states := found.states + 1, origins := found.origins.push (at_, way) } ⟨nodes.size, guide N'.state N'.state w w⟩
          nodes := nodes.push (N', w)
  return found

/-- Why an atlas is not accepted: the first place, for the reader of the output. -/
def whyOpen (P : Program) (σ : Setting) (early : Bool) (ps : List TParam) (exts : List Name) (P₀ : Proc) (w : List (Name × Term)) (A : Atlas) : String := Id.run do
  if !w.all (fun p => σ.okIn p.1 p.2) then return "a value is none of its channel"
  match chartF P σ early A.origins #[⟨FState.initial P₀, [], w⟩] with
  | none => return "the states cannot be computed again"
  | some l =>
    for k in List.range l.size do
      let some N := l[k]? | continue
      let S := N.state
      let some R := S.reachF | return s!"state {k}: what is reachable is not known"
      for (i, t) in S.T do
        if (S.T.lookup i).isNone then continue
        if coveredF P σ early ps exts l (A.edge k i) N R i t then continue
        if (S.listens P.D i t).isSome then return s!"an input leads to no state that is known"
        match stepF P σ S { task := i } with
        | none => return s!"a task has no step and does not sleep: a limit"
        | some r =>
          match A.edge k i false with
          | none => return "no edge"
          | some e =>
            let some V := l[e.to]? | return "no such state"
            let g := e.guide
            let parts := [("ext", exts.all (fun n => decide (g.d.ν.f n = n))), ("futures", storeAlike g.d.ν (FutVal.ren g.d.ν) r.2.Φ V.state.Φ),
              ("channels", storeAlike g.d.ν (MBox.ren g.d.ν) r.2.M V.state.M), ("groups", storeAlike g.d.γ (GEntry.ren g.d.γ g.d.ν) r.2.G V.state.G)]
            let bad := (parts.filter (fun p => !p.2)).map Prod.fst
            return s!"two states are not seen to be the same: {if bad.isEmpty then ["tasks"] else bad}"
      if !stateOk P σ early ps exts l (A.edge k) (A.skip k) N then return "without the next value it is no state that is known"
    return "all states are in order"

/-- What is known of a program after it. -/
inductive Verdict where
  /-- the traces that it has, all of them, by `tracesF` -/
  | exact (traces : List String)
  | tooLarge
  /-- `tracesF` does not accept the atlas -/
  | open_ (why : String)

/-- One comparison: a program with its inputs, and what Rust has found. -/
structure Compared where
  id : String
  found : Found
  verdict : Verdict
  /-- how many inputs there are, and whether they may come early -/
  inputs : Nat
  early : Bool
  waits : Nat := 0
  why : List String := []

def compare (src : Written) (σ : Setting) (most : Nat) (id : String) (early : Bool) (w : List (Name × Term)) (traces : List String) : Compared :=
  let isExt := fun n => (src.program.D.ext n).isSome
  if !src.checked then
    { id, found := {}, inputs := w.length, early, verdict := .open_ s!"it is not found to be well-typed: {whyNotChecked src}" } else
  let found := explore src.program σ early isExt src.start w most
  let c : Compared := { id, found, verdict := .tooLarge, inputs := w.length, early }
  if !found.complete then c else
  let exts := src.ext.map Prod.fst
  match tracesF src.program σ early src.start w src.ps exts found.atlas with
  | none => { c with verdict := .open_ (whyOpen src.program σ early src.ps exts src.start w found.atlas) }
  | some Ts =>
    let here := (Ts.map (fun (T, e) => shownAll T ++ shownEnd e)).eraseDups
    { c with
      verdict := .exact here
      waits := (Ts.filter (fun p => p.2 == .waits)).length
      why := (traces.filter (fun t => t ∉ here)).map (fun t => s!"{id}: not allowed, but found by Rust: {t}") ++
        (here.filter (fun t => t ∉ traces)).map (fun t => s!"{id}: allowed, but not found by Rust: {t}") }

def line (l : String) : Except String (List Compared) := do
  let j ← Json.parse l
  let id ← j.getObjValAs? String "id"
  let most := 4 * (← j.getObjValAs? Nat "states") + 1000
  let all : Read (List Compared) := do
    let src ← source (← field j "program") (j.getObjVal? "instances").toOption
    let read (j : Json) : Read (List (Name × Term) × List String) := do
      let w ← (← items j "inputs").toList.mapM given
      let traces ← (← items j "traces").toList.mapM (fun t => do
        return shownAll (← (← items t "trace").toList.mapM label) ++ shownEnd (← ending t))
      return (w, traces)
    let (w, traces) ← read j
    let early ← match j.getObjVal? "early" with
      | .ok e => some <$> read e
      | .error _ => pure none
    -- Every name that was read has a number below this.
    let low := (← get).size
    let σ := src.setting 5000 6 low
    let one := compare src σ most id false w traces
    return match early with
      | some (w, traces) => [one, compare src σ (4 * most) s!"{id}, inputs at any time" true w traces]
      | none => [one]
  return (← all #[]).1

def main (args : List String) : IO UInt32 := do
  let mut programs := 0
  let mut asking := 0
  let mut early := 0
  let mut waiting := 0
  let mut traces := 0
  let mut states := 0
  let mut steps := 0
  let mut wrong := 0
  let mut unread := 0
  let mut large := 0
  let mut undecided := 0
  let lines ← IO.FS.lines (args.headD "explored.jsonl")
  for l in lines do
    match line l with
    | .error e => IO.println s!"not read: {e}: {l.take 200}"; unread := unread + 1
    | .ok cs =>
      for c in cs do
        for w in c.why do IO.println w
        if c.early then early := early + 1 else programs := programs + 1
        if c.inputs > 0 && !c.early then asking := asking + 1
        states := states + c.found.states
        steps := steps + c.found.steps
        waiting := waiting + c.waits
        match c.verdict with
        | .exact Ts =>
          traces := traces + Ts.length
          if lines.size = 1 && c.why.isEmpty then
            IO.println s!"{c.id}: by the specification these are all traces that it may show, {Ts.length} in number{if c.inputs > 0 then ", for the inputs that it was given" else ""}"
        | .tooLarge => large := large + 1; IO.println s!"{c.id}: too many states"
        | .open_ why => undecided := undecided + 1; IO.println s!"{c.id}: not decided, with {c.found.states} states: {why}"
        if !c.why.isEmpty then wrong := wrong + 1
  let all := programs + early
  IO.println s!"{programs} programs, {asking} of them with inputs, and {early} of these again with inputs at any time: {all} explorations with {states} states and {steps} steps; {all - large - undecided} decided, with exactly {traces} traces, {waiting} of them of runs that wait; {wrong} with a difference; {large} too large; {undecided} not decided; {unread} lines not read"
  -- An exploration that was not decided is no comparison, so it does not pass either.
  return if wrong = 0 ∧ unread = 0 ∧ large = 0 ∧ undecided = 0 ∧ all > 0 then 0 else 1
