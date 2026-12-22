/-
**The sender's-cells gate** (2026-12-22, `notes/axiom-review/send-weak.md`). Not part of the lakefile; run

    lake env lean --run etc/SendCheck.lean [--selftest] MODULE...

normally through `etc/send-check.py`, which picks the modules and judges the output.

**What it guards.** grpc's `Marshal` reads a message after the caller gave it up (a handler's reply after the
handler returned), and its axioms (`Server.Serve`, `ClientConn.Invoke`, ...) ask of the caller only the
registered model's `send l m`. A `send` that holds none of the message's memory lets the caller keep writing
the message while grpc encodes it, which panics in Go: the axiom is false. Every registered model's
`send l m` must therefore hold a cell of the message `l` itself.

**The check** (`holds`). For every registration axiom (`grpcReqModelOf ... = some M`, and the three other
registries), `send l m` at variables `l`, `m` is unfolded structurally and must hold `l ↦{dq} v` or
`l.[T, F] ↦{dq} v`: in one side of a `∗` or `∧`, under `∃` and `□`, in both sides of an `∨`, in every arm of
a `match` or an `if`, and at every constructor of the argument a recursive definition is stuck on. Everything else (a pure fact, a wand, a `∀`, a `▷`, an invariant, a big `∗`, a cell of
another location, an opaque predicate, a term the check does not know) holds nothing: a shape the check
cannot read is a failure to look at, never a silent pass. It says one cell is held, not that all are.

**The hidden cells** (`hiddenGaps`). A message `T` that `send` holds field by field must name all three of its
hidden cells too (`state`, `sizeCache`, `unknownFields`), or a `T` whole. This is a check of what the text of
`send` and of the definitions it calls (instances and theorems excepted) names, for each message type: it does not see at which
location a cell is, nor whether it is held or only mentioned, and a message that `send` names no field of is not
reported. The gaps found are compared with `etc/send-hidden-known.txt` by `etc/send-check.py`.

Output, one JSON object a line: `reg` (`name`, `model`, `ok`, `gaps`), `selftest` (`name`, `ok`; with
`--selftest`).
-/
import Lean

open Lean Meta Elab

def jstr (s : String) : String := (Json.str s).compress

def REGISTRIES : List Name :=
  [`Perennial.EtcdGrove.grpcReqModelOf, `Perennial.EtcdGrove.grpcRepModelOf,
   `Perennial.EtcdGrove.streamReqModelOf, `Perennial.EtcdGrove.streamRepModelOf]

/-- `l`, `l.[T, F]`, `l.[T, F].[U, G]`, ... -/
partial def isCellOf (l e : Expr) : MetaM Bool := do
  let e ← whnfCore (← instantiateMVars e)
  if e == l then return true
  if e.getAppFn.constName?.map (·.getString!) == some "structFieldRef" then
    return (← isCellOf l e.appArg!)
  return false

/-- The location of a points-to: its first argument of type `Loc`. -/
def ptLoc? (e : Expr) : MetaM (Option Expr) := do
  for a in e.getAppArgs do
    if (← inferType a).getAppFn.constName?.map (·.getString!) == some "Loc" then return some a
  return none

/-- `e` with its variable `x`, of an inductive type, at each constructor (over fresh fields). -/
def splitOn {α} (e x : Expr) (k : Expr → MetaM α) : MetaM (Option (List α)) := do
  let t ← whnf (← inferType x)
  let some c := t.getAppFn.constName? | return none
  let some (.inductInfo iv) := (← getEnv).find? c | return none
  if iv.ctors.isEmpty || iv.numIndices != 0 then return none
  let params := t.getAppArgs[0:iv.numParams].toArray
  let rs ← iv.ctors.mapM fun ct => do
    let c0 := mkAppN (mkConst ct t.getAppFn.constLevels!) params
    forallTelescope (← inferType c0) fun fs _ => k (e.replaceFVar x (mkAppN c0 fs))
  return some rs

partial def holds (l e : Expr) (fuel : Nat := 400) : MetaM Bool := do
  let fuel + 1 := fuel | return false
  let e ← whnfCore (← instantiateMVars e)
  let under (b : Expr) : MetaM Bool :=
    lambdaTelescope b fun _ b' => holds l b' fuel
  if let some m ← matchMatcherApp? e then
    if m.alts.isEmpty then return false
    return ← m.alts.allM under
  let args := e.getAppArgs
  match e.getAppFn.constName? with
  | some ``ite | some ``dite =>
    if args.size < 5 then return false
    return (← under args[3]!) && (← under args[4]!)
  | some c =>
    match c.getString! with
    | "typedPointsto" | "typedPointstoWrap" | "typedPointstoDef" =>
      let some a ← ptLoc? e | return false
      return (← isCellOf l a)
    | s =>
      if c.getPrefix == `Iris.BI.BIBase then
        match s with
        | "sep" | "and" => return (← holds l args[args.size-2]! fuel) || (← holds l args[args.size-1]! fuel)
        | "or" => return (← holds l args[args.size-2]! fuel) && (← holds l args[args.size-1]! fuel)
        | "exists" => return (← under args[args.size-1]!)
        | "persistently" => return (← holds l args[args.size-1]! fuel)
        | "pure" | "wand" | "imp" | "forall" | "later" | "emp" => return false
        | _ => pure ()
      if let some e' ← unfoldDefinition? e then return ← holds l e' fuel
      -- a recursive definition stuck on a variable: every constructor's equation must hold a cell
      for x in args do
        if x.isFVar && x != l then
          let r ← splitOn e x fun e1 => do
            let some e2 ← unfoldDefinition? e1 | return false
            holds l e2 fuel
          if let some rs := r then
            if rs.all id then return true
      return false
  | none => return false

/-- `send` of the model `v` at fresh `l`, `m`. -/
def sendHolds (v : Expr) : MetaM Bool := do
  let s ← mkProjection v `send
  forallTelescope (← whnf (← inferType s)) fun xs _ => do
    if xs.size < 2 then throwError "send takes {xs.size} arguments"
    holds xs[0]! (mkAppN s #[xs[0]!, xs[1]!])

/-- The string of a `go!"..."` literal (a list of `BitVec.ofNat 8 n`). -/
partial def goLit? (e : Expr) (acc : String := "") : Option String :=
  if e.isAppOfArity ``List.nil 1 then some acc
  else if e.isAppOfArity ``List.cons 3 then
    match (e.getArg! 1).getAppArgs.back?.bind (fun a => a.rawNatLit? <|> a.nat?) with
    | some n => goLit? e.appArg! (acc.push (Char.ofNat n))
    | none => none
  else none

/-- What a `send` names: the fields of each type, the types held whole; and the applications visited. -/
structure Named where
  fields : Std.HashMap Name (Std.HashSet String) := {}
  whole : NameSet := {}
  seen : Std.HashSet Expr := {}

/-- Collects `structFieldRef T "F"` and `(l : Loc) ↦ (v : T)` in `e`, unfolding this repository's definitions
(at their arguments, so that `pbMsg T` names `T`'s cells), but not its instances. -/
partial def collect (env : Environment) (e : Expr) : StateM Named Unit := do
  if (← get).seen.contains e then return
  modify fun s => { s with seen := s.seen.insert e }
  match e with
  | .lam _ t b _ | .forallE _ t b _ => collect env t; collect env b
  | .letE _ t v b _ => collect env t; collect env v; collect env b
  | .mdata _ b | .proj _ _ b => collect env b
  | .app .. | .const .. =>
    let args := e.getAppArgs
    let f := e.getAppFn
    for a in args do collect env a
    let some c := f.constName? | collect env f; return
    if c.getString! == "structFieldRef" then
      for i in [0:args.size-1] do
        if let some fld := goLit? args[i+1]! then
          if let some t := args[i]!.getAppFn.constName? then
            modify fun s => { s with fields := s.fields.insert t ((s.fields.getD t {}).insert fld) }
    else if ["typedPointsto", "typedPointstoWrap"].contains c.getString! then
      for a in args do
        if let some t := a.getAppFn.constName? then
          if env.contains (t ++ `state') then modify fun s => { s with whole := s.whole.insert t }
    else if (`Perennial.EtcdGrove).isPrefixOf c && !Meta.isInstanceCore env c then
      if let some (.defnInfo d) := env.find? c then
        collect env ((d.value.instantiateLevelParams d.levelParams f.constLevels!).beta args)
  | _ => return

/-- The hidden cells `e` leaves out: `T: F, ...` for each protobuf message `T` it names a field of. -/
def hiddenGaps (env : Environment) (e : Expr) : List String :=
  let ((), r) := (collect env e).run {}
  let gaps := r.fields.toList.filterMap fun (t, fs) =>
    if !(env.contains (t ++ `state') && env.contains (t ++ `unknownFields')) || r.whole.contains t then none
    else match ["state", "sizeCache", "unknownFields"].filter (!fs.contains ·) with
      | [] => none
      | miss => some s!"{t.getString!}: {", ".intercalate miss}"
  gaps.mergeSort (· ≤ ·)

def regs (env : Environment) : Array Name :=
  env.constants.fold (init := #[]) fun acc n ci => match ci with
    | .axiomInfo v =>
      if (v.type.find? fun x => match x with | .const c _ => REGISTRIES.contains c | _ => false).isSome
      then acc.push n else acc
    | _ => acc

/-- A registration's model: the axiom's statement is `registry ... = some M` under its binders. -/
def checkReg (n : Name) : MetaM (Option (String × Bool × List String)) := do
  forallTelescope (← getConstInfo n).type fun _ b => do
    let some (_, lhs, rhs) := b.eq? | return none
    unless (lhs.getAppFn.constName?.map REGISTRIES.contains).getD false do return none
    unless rhs.isAppOfArity ``Option.some 2 do return none
    let v := rhs.appArg!
    let gaps := hiddenGaps (← getEnv) (← whnf (← mkProjection v `send))
    return some ((v.getAppFn.constName?.map toString).getD "?", ← sendHolds v, gaps)

/-- The negative tests, and two that must pass: (name, body at `l`, expected). -/
def SELFTESTS : List (String × String × Bool) :=
  [("st_null", "iprop(⌜l ≠ null⌝)", false),
   ("st_true", "iprop(True)", false),
   ("st_other", "iprop(⌜l ≠ null⌝ ∗ ∃ h : Loc, h ↦ (W64 0))", false),
   ("st_stored", "iprop(∃ h : Loc, h ↦ l)", false),
   ("st_or", "iprop(⌜l ≠ null⌝ ∨ l ↦ (W64 0))", false),
   ("st_wand", "iprop(l ↦ (W64 0) -∗ ⌜l ≠ null⌝)", false),
   ("st_arm", "(match m with | 0 => iprop(⌜l ≠ null⌝) | _ + 1 => iprop(l ↦ (W64 0)))", false),
   ("st_own", "iprop(⌜l ≠ null⌝ ∗ ∃ w : w64, l ↦ w)", true),
   ("st_ro", "iprop(□ (∃ w : w64, l ↦□ w) ∗ ⌜m = 0⌝)", true),
   ("st_arms", "(match m with | 0 => iprop(l ↦ (W64 1)) | _ + 1 => iprop(l ↦ (W64 0)))", true)]

/-- The hidden cells' tests: (name, body at `l`, the gaps expected). `authpb.Permission` is the message. -/
def HIDDEN_SELFTESTS : List (String × String × List String) :=
  let T := "Perennial.go_etcd_io.etcd.api.v3.authpb.Permission"
  [("sh_none", s!"iprop(∃ k : GoSlice, structFieldRef {T} go!\"Key\" l ↦□ k)",
     ["Permission: state, sizeCache, unknownFields"]),
   ("sh_state", s!"iprop((∃ k : GoSlice, structFieldRef {T} go!\"unknownFields\" l ↦□ k) ∗ ∃ c : w32, structFieldRef {T} go!\"sizeCache\" l ↦ c)",
     ["Permission: state"]),
   ("sh_whole", s!"iprop(∃ v : {T}, l ↦ v ∗ ∃ k : GoSlice, structFieldRef {T} go!\"Key\" l ↦□ k)", []),
   ("sh_msg", s!"iprop((∃ k : GoSlice, structFieldRef {T} go!\"Key\" l ↦□ k) ∗ sh_generic {T} l)", [])]

/-- A generic predicate for `sh_msg`: the hidden cells of a message of the type `T`. -/
def GENERIC : String := "def Perennial.EtcdGrove.sh_generic (T : Type) (l : Loc) : IProp GF :=
  iprop((∃ s : Perennial.google_golang_org.protobuf.internal.impl.MessageState, structFieldRef T go!\"state\" l ↦ s) ∗
    (∃ c : w32, structFieldRef T go!\"sizeCache\" l ↦ c) ∗ ∃ u : GoSlice, structFieldRef T go!\"unknownFields\" l ↦□ u)\n"

def PRELUDE : String := "
open Perennial Perennial.EtcdGrove Iris Iris.BI
noncomputable section
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
"

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules ((args.filter (!·.startsWith "--")).toArray.map fun m => { module := m.toName }) {} (loadExts := true)
  let ctx : Core.Context := { fileName := "<send-check>", fileMap := default, maxHeartbeats := 0, maxRecDepth := 100000 }
  let run {α} (env : Environment) (x : MetaM α) : IO α := do
    let (r, _) ← (x.run').toIO ctx { env := env }
    return r
  for n in regs env do
    match ← (run env (checkReg n)).toBaseIO with
    | .ok (some (m, ok, gaps)) =>
      IO.println s!"\{\"t\":\"reg\",\"name\":{jstr n.toString},\"model\":{jstr m},\"ok\":{ok},\"gaps\":{(toJson gaps).compress}}"
    | .ok none => pure ()
    | .error e =>
      IO.println s!"\{\"t\":\"reg\",\"name\":{jstr n.toString},\"model\":\"?\",\"ok\":false,\"why\":{jstr e.toString}}"
  if !args.contains "--selftest" then return 0
  let mut src := PRELUDE
  for (n, b, _) in SELFTESTS do src := src ++ s!"def {n} (l : Loc) (m : Nat) : IProp GF := {b}\n"
  src := src ++ GENERIC
  for (n, b, _) in HIDDEN_SELFTESTS do src := src ++ s!"def {n} (l : Loc) : IProp GF := {b}\n"
  let s ← IO.processCommands (Parser.mkInputContext src "<selftest>") {} (Command.mkState env {} {})
  let errs ← s.commandState.messages.toList.filterMapM fun m => do
    if m.severity == .error then return some (← m.toString) else return none
  for e in errs do IO.println s!"\{\"t\":\"selftest\",\"name\":\"elaboration\",\"ok\":false,\"why\":{jstr e}}"
  let env' := s.commandState.env
  for (n, _, want) in SELFTESTS do
    let r ← (run env' do
      lambdaTelescope (← getConstInfoDefn n.toName).value fun xs b => holds xs[xs.size-2]! b).toBaseIO
    let ok := match r with | .ok b => b == want | .error _ => false
    IO.println s!"\{\"t\":\"selftest\",\"name\":{jstr n},\"ok\":{ok}}"
  for (n, _, want) in HIDDEN_SELFTESTS do
    let ok := match env'.find? n.toName with
      | some (.defnInfo d) => hiddenGaps env' d.value == want
      | _ => false
    IO.println s!"\{\"t\":\"selftest\",\"name\":{jstr n},\"ok\":{ok}}"
  return 0
