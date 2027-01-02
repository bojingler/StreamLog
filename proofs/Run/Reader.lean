/-
Reads programs in the neutral form (`experiments/lowering/FORMAT.md`) as programs of the Lean development, for the programs of `Run/`.
Not proven: what is read wrongly here is another program.

Names, variables and type parameters become numbers, each text its own. A channel binds three names (§1.3): itself and its two ends.
The types are those of the file. What the file does not give is the instance at which a call of a polymorphic predicate or procedure
stands; it is left open (`Inst.id`), which no function that runs looks at.
-/
import StreamLog.Run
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

/-- The constants of the prelude's `std::error` and `std::outcome` are constructors without arguments in the development
(`outcomeOf`), those of all other types constants. -/
def bare (g : String) : Bool := g.startsWith "std::"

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
    return if args.isEmpty && !bare g then .const (.sym g) else .con g args
  | "name" => return .name (← number ("n " ++ (← text j "name")))
  | "end" => return .name (← number (s!"e {← text j "pole"} {← text j "name"}"))
  | "set" => return .setv (← (← items j "elements").toList.mapM term)
  | "ascription" => term (← field j "of") -- (§1.3: `(t : τ)` is the term `t`)
  | other => throw s!"no term: {other}"

def predicate (s : String) : PredSym :=
  if (tableSig (fun _ => 0) s).isSome then .builtin s else .user ⟨s, .param⟩

def query (j : Json) : Read (PredSym × List Term) := do
  return (predicate (← text j "predicate"), ← (← items j "args").toList.mapM term)


/-- `τ`, or `τ ; prom(σ₁), …` for messages with capabilities (§1.2). -/
def message (τ : Ty) (σs : List Ty) : Ty := if σs.isEmpty then τ else .msg τ σs

partial def type (j : Json) : Read Ty := do
  match ← text j "type" with
  | "int" => return .base .int
  | "rat" => return .base .rat
  | "string" => return .base .string
  | "data" => return .data (← text j "name") (← (← items j "args").toList.mapM type)
  | "param" =>
    let nf ← monadLift ((← field j "name_free").getBool?)
    return .param ⟨← number ("t " ++ (← text j "name")), nf⟩
  | "ch" => return .ch (← carried j)
  | "snd" => return .snd (← carried j)
  | "rcv" => return .rcv (← carried j)
  | "fut" => return .fut (← type (← field j "of"))
  | "set" => return .set (← type (← field j "of"))
  | other => throw s!"no type: {other}"
where
  carried (j : Json) : Read Ty := do
    return message (← type (← field j "payload")) (← (← items j "promises").toList.mapM type)

def variable_ (j : Json) (k : String := "variable") : Read Nat := do number ("v " ++ (← text j k))

def variables (j : Json) (k : String) : Read (List Nat) := do
  (← items j k).toList.mapM (fun y => do number ("v " ++ (← monadLift y.getStr?)))

def goal : List Json → Read Goal
  | [] => return .nil
  | j :: rest => do
    match ← text j "goal" with
    | "unify" => return .unify (← term (← field j "left")) (← term (← field j "right")) (← goal rest)
    | "call" => do let (p, ū) ← query (← field j "query"); return .call p ū (← goal rest)
    | "not" => do let (p, ū) ← query (← field j "query"); return .neg p ū (← goal rest)
    | "exists" => return .ex (← variable_ j) (← type (← field j "type")) (← goal rest)
    | "aggregate" => do
      let k ← match ← text j "aggregate" with
        | "count" => pure AggKind.count | "sum" => pure .sum | "min" => pure .min | "max" => pure .max
        | other => throw s!"no aggregate: {other}"
      let zs ← (← items j "tuple").toList.mapM (fun z => return (← variable_ z, ← type (← field z "type")))
      let (p, ū) ← query (← field j "query")
      return .agg k (← term (← field j "destination")) zs p ū (← goal rest)
    | other => throw s!"no goal: {other}"

/-! ### Processes -/

def capability (j : Json) : Read Cap := do
  match ← text j "capability" with
  | "future" => return .fut (← number ("n " ++ (← text j "name")))
  | "variable" => return .pvar (← variable_ j "name")
  | other => throw s!"no capability: {other}"

def actual (j : Json) : Read Actual := do
  if (j.getObjVal? "capability").isOk then return .cap (← capability j) else return .tm (← term j)

def called (j : Json) : Read (Ref × List Actual) := do
  return (⟨← text j "procedure", .param⟩, ← (← items j "args").toList.mapM actual)

def capabilities (j : Json) : Read (List Cap) := do (← items j "capabilities").toList.mapM capability

partial def process (j : Json) : Read Proc := do
  match ← text j "process" with
  | "0" => return .nil
  | "act" =>
    let a ← field j "act"
    let Q ← process (← field j "then")
    match ← text a "action" with
    | "send" => return .act (.sendc (← term (← field a "channel")) (← term (← field a "value")) (← capabilities a)) Q
    | "receive" => return .recvc (← term (← field a "channel")) (← variable_ a) (← variables a "promises") Q
    | "unify" => return .act (.unify (← term (← field a "left")) (← term (← field a "right"))) Q
    | "resolve" => return .act (.bind (← capability (← field a "promise")) (← term (← field a "value"))) Q
    | "wait" => return .act (.wait (← term (← field a "future")) (← variable_ a)) Q
    | "call" => let (q, es) ← called a; return .act (.call q es) Q
    | "spawn" => let (q, es) ← called a; return .act (.spawn q es) Q
    | "group" => let (q, es) ← called a; return .act (.group (← capability (← field a "outcome")) q es) Q
    | "once" => let (p, ū) ← query (← field a "query"); return .act (.once p ū) Q
    | "all" =>
      let (p, ū) ← query (← field a "query")
      let kind ← match ← text a "form" with
        | "all" => pure AllKind.dfs | "tabled all" => pure .tabled | "@gpu all" => pure .gpu
        | other => throw s!"no form of all: {other}"
      return .act (.all kind (← term (← field a "destination")) (← term (← field a "template")) p ū) Q
    | other => throw s!"no action: {other}"
  | "if" =>
    let (p, ū) ← query (← field j "query")
    return .ite p ū (← process (← field j "then")) (← process (← field j "else"))
  | "par" => return .par (← process (← field j "left")) (← process (← field j "right"))
  | "on" =>
    return .on (← term (← field j "channel")) (← variable_ j) (← variables j "promises") (← process (← field j "then"))
      (← process (← field j "else"))
  | "new channel" =>
    let c ← text j "name"
    let τ ← type (← field j "payload")
    let σs ← (← items j "promises").toList.mapM type
    let κ ← monadLift ((← field j "capacity").getNat?)
    return .newce (← number ("n " ++ c)) (← number ("e send " ++ c)) (← number ("e receive " ++ c)) (message τ σs) κ
      (← process (← field j "in"))
  | "new future" =>
    return .newf (← number ("n " ++ (← text j "name"))) (← type (← field j "type")) (← process (← field j "in"))
  | "exists" => return .ex (← variable_ j) (← type (← field j "type")) (← process (← field j "in"))
  | other => throw s!"no process: {other}"

/-! ### Programs -/

/-- A data declaration: its parameters, and its alternatives with their arguments. -/
abbrev Data := Sym × List TParam × List (Sym × List Ty)

/-- The prelude (§1.9), which the files do not write, each type with its alternatives in their fixed order. -/
def prelude : Read (List Data) := do
  let α : TParam := ⟨← number "t α", false⟩
  let β : TParam := ⟨← number "t β", false⟩
  let error := Ty.data "std::error" []
  return [("list", [α], [("nil", []), ("cons", [.param α, .data "list" [.param α]])]),
    ("option", [α], [("none", []), ("some", [.param α])]),
    ("pair", [α, β], [("pair", [.param α, .param β])]),
    ("std::error", [], [("std::fail", []), ("std::poisoned", [error]), ("std::closed", []), ("std::dropped", []),
      ("std::aborted", [])]),
    ("std::outcome", [], [("std::done", []), ("std::failed", [error])])]

def dataOf (j : Json) : Read Data := do
  let πs ← (← items j "parameters").toList.mapM (fun p => do
    return (⟨← number ("t " ++ (← text p "name")), ← monadLift ((← field p "name_free").getBool?)⟩ : TParam))
  let alts ← (← items j "alternatives").toList.mapM (fun a => do
    return (← text a "constructor", ← (← items a "args").toList.mapM type))
  return (← text j "name", πs, alts)

def mode (j : Json) : Read IO := do if (← text j "mode") == "+" then return .inp else return .out

/-- A program as it is read: what the functions that run need, and `Program` from it. -/
structure Source where
  /-- The constructors with arguments, those of the prelude with them. -/
  constructors : List Sym
  rank : Sym → Nat
  /-- The level of each predicate (§1.6): above those of the predicates that its clauses negate or aggregate, and not below those that they call. -/
  level : Sym → Nat
  clauses : Sym → List (List Var × Goal)
  program : Program
  main : Proc

/-- The predicates that a goal calls, and how far above them its own has to be. -/
def calledBy : Goal → List (Sym × Nat)
  | .nil => []
  | .unify _ _ G => calledBy G
  | .ex _ _ G => calledBy G
  | .call q _ G => here q 0 ++ calledBy G
  | .neg q _ G => here q 1 ++ calledBy G
  | .agg _ _ _ q _ G => here q 1 ++ calledBy G
where
  here : PredSym → Nat → List (Sym × Nat)
    | .user r, n => [(r.sym, n)]
    | .builtin _, _ => []

/-- The levels, raised until nothing changes; a program that is stratified has no more of them than predicates. -/
def levels (cs : List (Sym × List (List Var × Goal))) : List (Sym × Nat) :=
  (List.range (cs.length + 2)).foldl (fun l _ => cs.map (fun (p, cls) =>
    (p, (cls.flatMap (fun c => calledBy c.2)).foldl (fun n (q, k) => max n ((l.lookup q).getD 0 + k)) 0))) []

/-- The predicates of the bulk queries of a process. -/
partial def asked : Proc → List Sym
  | .act (.all kd _ _ (.user p) _) Q => if kd == .dfs then asked Q else p.sym :: asked Q
  | .act _ Q => asked Q
  | .ite _ _ P Q | .par P Q | .on _ _ _ P Q => asked P ++ asked Q
  | .newc _ _ _ P | .newf _ _ P | .ex _ _ P | .recvc _ _ _ P | .newce _ _ _ _ _ P => asked P
  | .nil => []

/-- The clauses of each predicate; the rows of a table are clauses without variables (§1.6, §3.6). -/
def clauses (j : Json) : Read (List (Sym × List (List Var × Goal))) := do
  let preds ← (← items j "predicates").toList.mapM (fun p => do
    let cs ← (← items p "clauses").toList.mapM (fun c => do
      return (← variables c "parameters", ← goal (← items c "body").toList))
    return (← text p "name", cs))
  let tables ← (← items j "tables").toList.mapM (fun t => do
    let cs ← (← items t "rows").toList.mapM (fun row => do
      let vs ← (← monadLift row.getArr?).toList.mapM term
      let ys := List.range vs.length
      return (ys, (ys.zip vs).foldr (fun (y, v) G => Goal.unify (.var y) v G) .nil))
    return (← text t "name", cs))
  return preds ++ tables

def source (j : Json) : Read Source := do
  let ext ← (← items j "ext").toList.mapM (fun c => do
    return (← number ("n " ++ (← text c "name")), Ty.ch (← type (← field c "type"))))
  let datas := (← prelude) ++ (← (← items j "data").toList.mapM dataOf)
  let cs ← clauses j
  let signature (p : Json) : Read (Sym × List (StreamLog.IO × Ty)) := do
    return (← text p "name", ← (← items p "signature").toList.mapM (fun a => do return (← mode a, ← type (← field a "type"))))
  let sigs ← ((← items j "predicates").toList ++ (← items j "tables").toList).mapM signature
  let procs ← (← items j "procedures").toList.mapM (fun q => do
    let sig ← (← items q "signature").toList.mapM (fun a => do
      match a.getObjVal? "promise" with
      | .ok τ => return ParamTy.prom (← type τ)
      | .error _ => return ParamTy.val (← mode a) (← type (← field a "type")))
    let c ← match (← items q "clauses").toList with
      | [c] => pure c
      | _ => throw "a procedure has one clause"
    return (← text q "name", sig, ← variables c "parameters", ← process (← field c "body")))
  let main ← process (← field j "main")
  let places := datas.flatMap (fun (_, _, alts) => (alts.map Prod.fst).zip (List.range alts.length))
  let rank : Sym → Nat := fun g => (places.lookup g).getD 0
  let cls : Sym → List (List Var × Goal) := fun p => (cs.lookup p).getD []
  let D : Decls :=
    { dataParams := fun δ => (datas.lookup δ).map Prod.fst
      constOf := fun a => (datas.find? (fun d => d.2.2.any (fun c => c.1 == a && c.2.isEmpty && !bare a))).map Prod.fst
      conSig := fun g => datas.findSome? (fun d =>
        (d.2.2.find? (fun c => c.1 == g && (!c.2.isEmpty || bare g))).map (fun c => (c.2, d.1)))
      predSig := fun p => sigs.lookup p
      procSig := fun q => (procs.lookup q).map Prod.fst
      -- The checker has found those eligible for which there is a bulk query; no function looks at it.
      gpuEligible := fun p => p ∈ asked main ++ procs.flatMap (fun q => asked q.2.2.2)
      ext := fun c => ext.lookup c
      procClause := fun q => (procs.lookup q).map Prod.snd
      builtinSig := tableSig rank }
  let levs := levels cs
  return { constructors := datas.flatMap (fun d => d.2.2.map Prod.fst), rank, level := fun p => (levs.lookup p).getD 0, clauses := cls, main
           program :=
            { D, predVariants := clauseVariants D cls, procVariant := procVariants D, lt := Term.Prec rank,
              bulkExt := fun _ _ => False, interp := tableInterp rank, completions := tableRun rank,
              aggregate := aggOf rank } }

/-! ### What a run shows -/

def errorOf : List String → Except String Err
  | ["fail"] => return .fail
  | ["closed"] => return .closed
  | ["dropped"] => return .dropped
  | ["aborted"] => return .aborted
  | "poisoned" :: rest => return .poisoned (← errorOf rest)
  | other => throw s!"no error: {other}"

/-- A value for a channel of the environment. -/
def given (j : Json) : Read (Name × Term) := do return (← number ("n " ++ (← text j "channel")), ← term (← field j "value"))

def label (j : Json) : Read Label13 := do
  let error : Read Err := do errorOf (← (← items j "error").toList.mapM (fun e => monadLift e.getStr?))
  match ← text j "label" with
  | "out" => do let (c, v) ← given j; return .out c v
  | "in" => do let (c, v) ← given j; return .inp c v
  | "err" => return .err (← error)
  | "caught" => return .caught (← error)
  | other => throw s!"no label: {other}"

def ending (j : Json) : Read End := do
  match ← text j "end" with
  | "ok" => return .ok
  | "dead" => return .dead
  | "waits" => return .waits
  | other => throw s!"no end: {other}"

def shownEnd : End → String
  | .ok => "✓"
  | .dead => "δ"
  | .waits => "waits"


/-- A label for a message, with the numbers that the reader gave. -/
def shown : Label13 → String
  | .tau => "τ"
  | .out c v => s!"{c}!{repr v}"
  | .inp c v => s!"{c}?{repr v}"
  | .err e => s!"err({repr e})"
  | .caught e => s!"caught({repr e})"
  | .ok => "✓"
  | .dead => "δ"
