import Lean
open Lean Meta

/-! For every axiom of this repository whose statement reaches `target` (through definitions'
bodies): the polarities at which `target` occurs in it, `+` (a stronger `target` makes the axiom
claim more), `-` (claim less), `?` (under a connective this analysis does not know). -/

partial def reachSet (env : Environment) (target : Name) : IO NameSet := do
  let memo ← IO.mkRef ({} : Std.HashMap Name Bool)
  let rec go (n : Name) : IO Bool := do
    if n == target then return true
    if let some r := (← memo.get).get? n then return r
    memo.modify (·.insert n false)
    let some ci := env.find? n | return false
    let exprs : List Expr := match ci with
      | .defnInfo d => [d.type, d.value]
      | .inductInfo i => [i.type]
      | .ctorInfo c => [c.type]
      | .thmInfo _ | .axiomInfo _ => []
      | _ => [ci.type]
    let extra := match ci with | .inductInfo i => i.ctors | _ => []
    let mut r := false
    for e in exprs do
      for c in e.getUsedConstants do
        if ← go c then r := true; break
      if r then break
    if !r then
      for c in extra do
        if ← go c then r := true; break
    memo.modify (·.insert n r)
    return r
  let mut s : NameSet := {}
  for (n, _) in env.constants.toList do
    if ← go n then s := s.insert n
  return s

abbrev Pols := Array (Int × List Name)

def neg (s : Int) : Int := -s

partial def pol (rs : NameSet) (target : Name) (e : Expr) (s : Int) (fuel : Nat) (path : List Name := []) : MetaM Pols := do
  let e ← instantiateMVars e
  if !(e.getUsedConstants.any rs.contains) then return #[]
  if fuel == 0 then return #[(2, path)]
  let fuel := fuel - 1
  match e with
  | .mdata _ b => pol rs target b s fuel path
  | .forallE n t b bi =>
    withLocalDecl n bi t fun x => do
      let a ← pol rs target t (neg s) fuel path
      let c ← pol rs target (b.instantiate1 x) s fuel path
      return a ++ c
  | .lam n t b bi =>
    withLocalDecl n bi t fun x => pol rs target (b.instantiate1 x) s fuel path
  | .letE _ _ v b _ => pol rs target (b.instantiate1 v) s fuel path
  | _ =>
  let f := e.getAppFn
  let args := e.getAppArgs
  let last (k : Nat) : Array Expr := args.extract (args.size - k) args.size
  match f with
  | .const c _ =>
    if c == target then return #[(s, path)]
    let sn := c.toString
    let mono (k : Nat) := do
      let mut out := #[]
      for a in last k do out := out ++ (← pol rs target a s fuel path)
      return out
    if c == `Iris.BI.BIBase.wand || c == `Iris.BI.BIBase.imp then
      if args.size < 2 then return #[(0, path)]
      let a := args[args.size - 2]!; let b := args[args.size - 1]!
      return (← pol rs target a (neg s) fuel path) ++ (← pol rs target b s fuel path)
    if c == `Iris.BI.BIBase.Entails then
      let a := args[args.size - 2]!; let b := args[args.size - 1]!
      return (← pol rs target a (neg s) fuel path) ++ (← pol rs target b s fuel path)
    if c == `Iris.BI.BIBase.sep || c == `Iris.BI.BIBase.and || c == `Iris.BI.BIBase.or ||
       c == `And || c == `Or then return ← mono 2
    if c == `Iris.BI.BIBase.persistently || c == `Iris.BI.BIBase.later ||
       c == `Iris.BI.BIBase.pure || c == `Iris.BI.BIBase.forall || c == `Iris.BI.BIBase.exists ||
       c == `Exists || c == `Iris.BUpd.bupd || c == `Iris.FUpd.fupd then return ← mono 1
    if c == `Not then
      return ← pol rs target args[0]! (neg s) fuel path
    if sn.endsWith "Wp.wp" then return ← mono 1
    if c == `ite || c == `dite then return ← mono 2
    if (← Meta.isMatcher c) then
      if let some info ← Meta.getMatcherInfo? c then
        return ← mono info.numAlts
    if c == `Iff || c == `Eq || c == `Ne then
      let mut out := #[]
      for a in args do
        let p ← pol rs target a s fuel path
        out := out ++ p.map (fun (_, q) => ((0 : Int), `Iff :: q))
      return out
    if (sn.splitOn "bigSep").length > 1 || (sn.splitOn "bigOp").length > 1 then return ← mono 2
    if let some e' ← unfoldDefinition? e then
      return ← pol rs target (← whnfCore e') s fuel (c :: path)
    let mut out := #[]
    for a in args do
      let p ← pol rs target a s fuel path
      out := out ++ p.map (fun (_, q) => ((0 : Int), q))
    return out
  | .proj .. =>
    let e' ← whnf e
    if e' == e then return #[(0, path)] else pol rs target e' s fuel path
  | _ =>
    let e' ← whnfCore e
    if e' != e then return ← pol rs target e' s fuel path
    let mut out := #[]
    for a in args do
      let p ← pol rs target a s fuel path
      out := out ++ p.map (fun (_, q) => ((0 : Int), q))
    return out

def main (args : List String) : IO UInt32 := do
  let target := args.head!.toName
  let mods := (args.drop 1).toArray.map String.toName
  initSearchPath (← findSysroot)
  let env ← importModules (mods.map fun m => { module := m }) {}
  let rs ← reachSet env target
  for (n, ci) in env.constants.toList do
    if let .axiomInfo a := ci then
      let some mi := env.getModuleIdxFor? n | continue
      let m := env.header.moduleNames[mi.toNat]!
      let cs := m.components.map toString
      unless cs.take 2 |>.any (fun c => c == "Proof" || c == "Spec") do continue
      unless a.type.getUsedConstants.any rs.contains do continue
      let ctx : Core.Context := { fileName := "", fileMap := default, maxHeartbeats := 0 }
      let st : Core.State := { env }
      try
        let (ps, _) ← (MetaM.run' (pol rs target a.type 1 400)).toIO ctx st
        let plus := ps.any (·.1 == 1); let minus := ps.any (·.1 == -1); let unk := ps.any (·.1 == 0); let fuelOut := ps.any (·.1 == 2)
        IO.println s!"POL {n} [{m}] {if plus then "+" else ""}{if minus then "-" else ""}{if unk then "?" else ""}{if fuelOut then "F" else ""}"
        let mut seen : Std.HashSet String := {}
        for (sg, q) in ps do
          let line := s!"  {if sg == 1 then "+" else if sg == -1 then "-" else if sg == 2 then "F" else "?"} {" < ".intercalate ((q.reverse.map toString).filter (fun _ => true))}"
          unless seen.contains line do
            seen := seen.insert line
            IO.println line
      catch ex => IO.println s!"POL {n} [{m}] ERROR {ex}"
  return 0
