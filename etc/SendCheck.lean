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
cannot read is a failure to look at, never a silent pass. It says one cell is held, not that all are: which
fields `send` leaves out is not checked here.

Output, one JSON object a line: `reg` (`name`, `model`, `ok`), `selftest` (`name`, `ok`; with `--selftest`).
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

def regs (env : Environment) : Array Name :=
  env.constants.fold (init := #[]) fun acc n ci => match ci with
    | .axiomInfo v =>
      if (v.type.find? fun x => match x with | .const c _ => REGISTRIES.contains c | _ => false).isSome
      then acc.push n else acc
    | _ => acc

/-- A registration's model: the axiom's statement is `registry ... = some M` under its binders. -/
def checkReg (n : Name) : MetaM (Option (String × Bool)) := do
  forallTelescope (← getConstInfo n).type fun _ b => do
    let some (_, lhs, rhs) := b.eq? | return none
    unless (lhs.getAppFn.constName?.map REGISTRIES.contains).getD false do return none
    unless rhs.isAppOfArity ``Option.some 2 do return none
    let v := rhs.appArg!
    return some ((v.getAppFn.constName?.map toString).getD "?", ← sendHolds v)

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
    | .ok (some (m, ok)) =>
      IO.println s!"\{\"t\":\"reg\",\"name\":{jstr n.toString},\"model\":{jstr m},\"ok\":{ok}}"
    | .ok none => pure ()
    | .error e =>
      IO.println s!"\{\"t\":\"reg\",\"name\":{jstr n.toString},\"model\":\"?\",\"ok\":false,\"why\":{jstr e.toString}}"
  if !args.contains "--selftest" then return 0
  let mut src := PRELUDE
  for (n, b, _) in SELFTESTS do src := src ++ s!"def {n} (l : Loc) (m : Nat) : IProp GF := {b}\n"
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
  return 0
