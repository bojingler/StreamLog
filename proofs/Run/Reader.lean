/-
Reads programs in the neutral form (`experiments/lowering/FORMAT.md`) as programs of the Lean development, for the programs of `Run/`.
Not proven: what is read wrongly here is another program.

Names, variables and type parameters become numbers, each text its own. A channel binds three names (§1.3): itself and its two ends.
What comes out is a `Written`, a program as lists, for which `Written.checked` says whether it is well-typed, and that is proven. So nobody has
to believe what the Rust checker has found: the instances at the calls of polymorphic predicates and procedures, the levels and the groups of the
predicates, which are worked out here; if something of it is wrong, `checked` says no.
-/
import StreamLog.Checked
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

/-! ### Instances -/

/-- One instance: the types for the parameters of what is called. -/
abbrev At := List (TParam × Ty)

def instanceOf (j : Json) : Read At := do
  (← monadLift j.getArr?).toList.mapM (fun e => do
    return (⟨← number ("t " ++ (← text e "name")), ← monadLift ((← field e "name_free").getBool?)⟩, ← type (← field e "type")))

/-- The instances of each clause of what is listed. -/
def instancesOf (j : Json) : Read (List (Sym × List (List At))) := do
  (← monadLift j.getArr?).toList.mapM (fun e => do
    return (← text e "name", ← (← items e "clauses").toList.mapM (fun c => do (← monadLift c.getArr?).toList.mapM instanceOf)))

/-- Takes the next instance, if what is called has type parameters. All other parameters get what `other` says: in a clause they stand for
themselves, in the initial process for a closed type, since a running program has closed instances only. -/
def placed (many : Sym → Bool) (other : Inst) (q : Ref) : StateM (List At) Ref := do
  if !many q.sym then return ⟨q.sym, other⟩
  match ← get with
  | [] => return ⟨q.sym, other⟩
  | l :: rest => set rest; return ⟨q.sym, fun π => (l.lookup π).getD (other π)⟩

def placedP (many : Sym → Bool) (other : Inst) : PredSym → StateM (List At) PredSym
  | .user r => return .user (← placed many other r)
  | .builtin b => return .builtin b

/-- Puts the instances to the calls of a goal, in the order in which they stand. -/
def placedG (many : Sym → Bool) (other : Inst) : Goal → StateM (List At) Goal
  | .nil => return .nil
  | .unify t u G => return .unify t u (← placedG many other G)
  | .call p ū G => return .call (← placedP many other p) ū (← placedG many other G)
  | .ex x τ G => return .ex x τ (← placedG many other G)
  | .neg p ū G => return .neg (← placedP many other p) ū (← placedG many other G)
  | .agg k d zs p ū G => return .agg k d zs (← placedP many other p) ū (← placedG many other G)

def placedA (many : Sym → Bool) (other : Inst) : Action → StateM (List At) Action
  | .call q es => return .call (← placed many other q) es
  | .spawn q es => return .spawn (← placed many other q) es
  | .group w q es => return .group w (← placed many other q) es
  | .once p ū => return .once (← placedP many other p) ū
  | .all kd d t p ū => return .all kd d t (← placedP many other p) ū
  | a => return a

def placedQ (many : Sym → Bool) (other : Inst) : Proc → StateM (List At) Proc
  | .nil => return .nil
  | .act a P => return .act (← placedA many other a) (← placedQ many other P)
  | .ite p ū P Q => return .ite (← placedP many other p) ū (← placedQ many other P) (← placedQ many other Q)
  | .par P Q => return .par (← placedQ many other P) (← placedQ many other Q)
  | .newc c τ κ P => return .newc c τ κ (← placedQ many other P)
  | .newf φ τ P => return .newf φ τ (← placedQ many other P)
  | .ex x τ P => return .ex x τ (← placedQ many other P)
  | .recvc k x ys P => return .recvc k x ys (← placedQ many other P)
  | .on k x ys P Q => return .on k x ys (← placedQ many other P) (← placedQ many other Q)
  | .newce c cp cm τ κ P => return .newce c cp cm τ κ (← placedQ many other P)

/-! ### The whole -/

/-- What each predicate uses, itself with it: as often as it gets more. -/
def uses (cs : List (Sym × List (List Var × Goal))) : List (Sym × List Sym) :=
  let direct := cs.map (fun (p, cls) => (p, (p :: cls.flatMap (fun c => (calledBy c.2).map Prod.fst)).eraseDups))
  let size (l : List (Sym × List Sym)) := (l.map (fun e => e.2.length)).sum
  let more (l : List (Sym × List Sym)) := l.map (fun (p, qs) => (p, (qs.flatMap (fun q => (l.lookup q).getD [q])).eraseDups))
  ((List.range cs.length).foldl (fun (l, done) _ => if done then (l, true) else let l' := more l; (l', size l' == size l)) (direct, false)).1

/-- Numbers for the groups (§1.9): each comes after those that it uses. -/
def groupsOf (us : List (Sym × List Sym)) : List (Sym × Nat) :=
  us.map (fun (p, qs) =>
    let first := us.findIdx (fun (q, rs) => p ∈ rs && q ∈ qs)
    (p, qs.length * (us.length + 1) + first))

/-- The program of a line, with the instances if the line has them. -/
def source (j : Json) (inst : Option Json := none) : Read Written := do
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
  let (ofPreds, ofProcs, ofMain) ← match inst with
    | some i => do
      let main ← (← items i "main").toList.mapM instanceOf
      pure (← instancesOf (← field i "predicates"), ← instancesOf (← field i "procedures"), main)
    | none => pure ([], [], [])
  let params (sig : List ParamTy) : List TParam := sig.flatMap (fun | .val _ τ => τ.params | .prom τ => τ.params)
  let many : Sym → Bool := fun s => ((sigs.lookup s).any (fun sig => sig.any (fun e => !e.2.params.isEmpty))) ||
    (procs.lookup s).any (fun q => !(params q.1).isEmpty)
  let cs := cs.map (fun (p, cls) => (p, (cls.zip (((ofPreds.lookup p).getD []) ++ List.replicate cls.length [])).map (fun (c, l) =>
    (c.1, (placedG many .param c.2 l).1))))
  let procs := procs.map (fun (q, sig, ys, B) => (q, sig, ys, (placedQ many .param B (((ofProcs.lookup q).bind List.head?).getD [])).1))
  let us := uses cs
  let bulk := (asked main ++ procs.flatMap (fun q => asked q.2.2.2)).eraseDups
  return { datas := datas.map (fun (δ, πs, _) => (δ, πs))
           consts := datas.flatMap (fun (δ, _, alts) => (alts.filter (fun c => c.2.isEmpty && !bare c.1)).map (fun c => (c.1, δ)))
           cons := datas.flatMap (fun (δ, _, alts) => (alts.filter (fun c => !c.2.isEmpty || bare c.1)).map (fun c => (c.1, c.2, δ)))
           ranks := datas.flatMap (fun (_, _, alts) => (alts.map Prod.fst).zip (List.range alts.length))
           ext, sigs, clauses := cs, procs, main := (placedQ many (fun _ => .base .int) main ofMain).1
           ps := (datas.flatMap (fun d => d.2.1) ++ sigs.flatMap (fun s => s.2.flatMap (fun e => e.2.params)) ++
             procs.flatMap (fun q => params q.2.1)).eraseDups
           levels := levels cs, groups := groupsOf us, bulk := bulk.map (fun p => (p, (us.lookup p).getD [p])) }

/-- Why `checked` says no, in words: the first part that it does not accept. -/
def whyNotChecked (W : Written) : String :=
  if !W.declsB then "the declarations" else
  match W.clauses.find? (fun e => !W.predB e), W.procs.find? (fun e => !W.procedureB e), W.bulk.find? (fun e => !W.flatB e.1 e.2) with
  | some e, _, _ => s!"the clauses of {e.1}"
  | none, some e, _ => s!"the clause of {e.1}"
  | none, none, some e => s!"that {e.1} can be asked as a bulk query"
  | none, none, none => if W.startB then "nothing" else "the initial process"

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
