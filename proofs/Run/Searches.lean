/-
Holds the searches of the Rust reference machine against the search that is proven (`StreamLog.search_correct`).

    lowering searches conformance .claude/skills 300 1 > searches.jsonl
    lake env lean --run Run/Searches.lean searches.jsonl

Each line of the file is a program in the neutral form (`experiments/lowering/FORMAT.md`) with queries that its tasks ask, and
for each query the answers of the Rust machine in their order. This program reads the pure part, runs `search`, and compares:
the same answers, as often and in the same order, and an end where the other has one.

The theorem speaks of well-typed, stratified programs. That these are is the judgement of the Rust checker, which accepted them.
Not proven is this reader, too, and that the Rust program wrote down what it did.
-/
import StreamLog.Walk
import StreamLog.Aggregates
import Lean.Data.Json

open StreamLog
open Lean (Json)

/-- Names and variables of the file become numbers, each text its own. -/
abbrev Read := StateT (Array String) (Except String)

def number (s : String) : Read Nat := do
  let known ← get
  match known.idxOf? s with
  | some i => return i
  | none => set (known.push s); return known.size

def field (j : Json) (k : String) : Read Json := monadLift (j.getObjVal? k)
def text (j : Json) (k : String) : Read String := do monadLift ((← field j k).getStr?)
def items (j : Json) (k : String) : Read (Array Json) := do monadLift ((← field j k).getArr?)

def integer (s : String) : Read Int :=
  match s.toInt? with | some n => return n | none => throw s!"no integer: {s}"

partial def term (j : Json) : Read Term := do
  match ← text j "term" with
  | "var" => return .var (← number ("v " ++ (← text j "name")))
  | "int" => return .const (.int (← integer (← text j "value")))
  | "rat" =>
    match (← text j "value").splitOn "/" with
    | [n, d] => return ratTerm ((← integer n) / ((← integer d : Int) : Rat))
    | [n] => return .const (.int (← integer n))
    | _ => throw "no rational"
  | "string" => return .const (.str (← text j "value"))
  | "con" =>
    let args ← (← items j "args").toList.mapM term
    let g ← text j "name"
    return if args.isEmpty then .const (.sym g) else .con g args
  | "name" => return .name (← number ("n " ++ (← text j "name")))
  | "end" => return .name (← number (s!"e {← text j "pole"} {← text j "name"}"))
  | "set" => return .setv (← (← items j "elements").toList.mapM term)
  | other => throw s!"no term: {other}"

def predicate (s : String) : PredSym :=
  if (tableSig (fun _ => 0) s).isSome then .builtin s else .user ⟨s, .param⟩

def query (j : Json) : Read (PredSym × List Term) := do
  return (predicate (← text j "predicate"), ← (← items j "args").toList.mapM term)

/-- The types of a program say nothing about its searches: `int` stands for each. -/
def goal : List Json → Read Goal
  | [] => return .nil
  | j :: rest => do
    match ← text j "goal" with
    | "unify" => return .unify (← term (← field j "left")) (← term (← field j "right")) (← goal rest)
    | "call" => do let (p, ū) ← query (← field j "query"); return .call p ū (← goal rest)
    | "not" => do let (p, ū) ← query (← field j "query"); return .neg p ū (← goal rest)
    | "exists" => return .ex (← number ("v " ++ (← text j "variable"))) (.base .int) (← goal rest)
    | "aggregate" => do
      let k ← match ← text j "aggregate" with
        | "count" => pure AggKind.count | "sum" => pure .sum | "min" => pure .min | "max" => pure .max
        | other => throw s!"no aggregate: {other}"
      let zs ← (← items j "tuple").toList.mapM (fun z => return (← number ("v " ++ (← text z "variable")), Ty.base .int))
      let (p, ū) ← query (← field j "query")
      return .agg k (← term (← field j "destination")) zs p ū (← goal rest)
    | other => throw s!"no goal: {other}"

/-- The clauses of each predicate; the rows of a table are clauses without variables (§1.6, §3.6). -/
def clauses (j : Json) : Read (List (Sym × List (List Var × Goal))) := do
  let preds ← (← items j "predicates").toList.mapM (fun p => do
    let cs ← (← items p "clauses").toList.mapM (fun c => do
      let ys ← (← items c "parameters").toList.mapM (fun y => do number ("v " ++ (← monadLift y.getStr?)))
      return (ys, ← goal (← items c "body").toList))
    return (← text p "name", cs))
  let tables ← (← items j "tables").toList.mapM (fun t => do
    let cs ← (← items t "rows").toList.mapM (fun row => do
      let vs ← (← monadLift row.getArr?).toList.mapM term
      let ys := List.range vs.length
      return (ys, (ys.zip vs).foldr (fun (y, v) G => Goal.unify (.var y) v G) .nil))
    return (← text t "name", cs))
  return preds ++ tables

/-- The places of the alternatives in the declarations, the prelude first. -/
def ranks (j : Json) : Read (List (String × Nat)) := do
  let own ← (← items j "data").toList.mapM (fun d => do
    let alts ← (← items d "alternatives").toList.mapM (fun a => text a "constructor")
    return alts.zip (List.range alts.length))
  return own.flatten ++ [("nil", 0), ("cons", 1), ("std::done", 0), ("std::failed", 1), ("std::fail", 0), ("std::closed", 1),
    ("std::aborted", 2)]

/-- The program of the clauses, with the built-ins and the aggregates of the specification. -/
def programOf (rank : Sym → Nat) (cls : Sym → List (List Var × Goal)) : Program where
  D := { dataParams := fun _ => none, constOf := fun _ => none, conSig := fun _ => none, predSig := fun _ => some [],
         procSig := fun _ => none, gpuEligible := fun _ => False, ext := fun _ => none, procClause := fun _ => none,
         builtinSig := tableSig rank }
  predVariants := clauseVariants
    { dataParams := fun _ => none, constOf := fun _ => none, conSig := fun _ => none, predSig := fun _ => some [],
      procSig := fun _ => none, gpuEligible := fun _ => False, ext := fun _ => none, procClause := fun _ => none,
      builtinSig := tableSig rank } cls
  procVariant := fun _ _ _ => False
  lt := Term.Prec rank
  bulkExt := fun _ _ => False
  interp := tableInterp rank
  completions := tableRun rank
  aggregate := aggOf rank

structure Counts where
  programs : Nat := 0
  ended : Nat := 0
  open' : Nat := 0
  answers : Nat := 0
  wrong : Nat := 0
  unread : Nat := 0

def line (l : String) : Except String (String × Nat × Nat × Nat × List String) := do
  let j ← Json.parse l
  let id ← j.getObjValAs? String "id"
  let run : Read (Nat × Nat × Nat × List String) := do
    let prog ← field j "program"
    let cs ← clauses prog
    let rs ← ranks prog
    let rank : Sym → Nat := fun g => (rs.lookup g).getD 0
    let cls : Sym → List (List Var × Goal) := fun p => (cs.lookup p).getD []
    let P := programOf rank cls
    let mut (ended, still, answers, wrong) := (0, 0, 0, [])
    for s in ← items j "searches" do
      let (p, ū) ← query (← field s "query")
      let theirs ← (← items s "answers").toList.mapM (fun a => do (← monadLift a.getArr?).toList.mapM term)
      let over ← monadLift ((← field s "ended").getBool?)
      let steps ← monadLift ((← field s "steps").getNat?)
      -- As many steps as the other took; where it has not ended, only until there are as many answers.
      let found := search P cls (steps + 3000) 6 (fun Y => !over && Y.length ≥ theirs.length) p ū
      match found with
      | some (Ξ, Y) =>
        let ours := Y.map (fun η => Term.substL η ū)
        if ours = theirs ∧ (over → Ξ.isEmpty) then
          answers := answers + theirs.length
          if over then ended := ended + 1 else still := still + 1
        else wrong := s!"{repr p} {repr ū}: theirs {repr theirs}, proven {repr ours}" :: wrong
      | none => wrong := s!"{repr p} {repr ū}: theirs {theirs.length} answers in {steps} steps, and not found" :: wrong
    return (ended, still, answers, wrong)
  let ((ended, still, answers, wrong), _) ← run #[]
  return (id, ended, still, answers, wrong)

def main (args : List String) : IO UInt32 := do
  let mut c : Counts := {}
  for l in ← IO.FS.lines (args.headD "searches.jsonl") do
    match line l with
    | .error e => IO.println s!"not read: {e}: {l.take 200}"; c := { c with unread := c.unread + 1 }
    | .ok (id, ended, still, answers, wrong) =>
      for w in wrong do IO.println s!"{id}: {w}"
      c := { c with programs := c.programs + 1, ended := c.ended + ended, open' := c.open' + still,
                    answers := c.answers + answers, wrong := c.wrong + wrong.length }
  IO.println s!"{c.programs} programs: {c.ended} searches to their end and {c.open'} begun, {c.answers} answers the same and in the same order; {c.wrong} searches different; {c.unread} lines not read"
  return if c.wrong = 0 ∧ c.unread = 0 ∧ c.programs > 0 then 0 else 1
