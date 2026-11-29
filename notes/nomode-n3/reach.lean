import Lean
open Lean

/-- Which of this repository's axioms, and which theorems of the given root modules, reach one of
the target names through their statements and the bodies of the definitions those name (not
through proofs). Memoized: the targets each constant reaches. usage: reach.lean TARGETS MODULE... -/

def deps (ci : ConstantInfo) : Array Name := Id.run do
  let mut cs := ci.type.getUsedConstants
  match ci with
  | .defnInfo d => cs := cs ++ d.value.getUsedConstants
  | .opaqueInfo d => cs := cs ++ d.value.getUsedConstants
  | .inductInfo d => for c in d.ctors do cs := cs.push c
  | .ctorInfo d => cs := cs.push d.induct
  | _ => pure ()
  return cs

partial def reach (env : Environment) (loc : Name → Bool) (tgt : Name → Option Nat) (n : Name)
    (memo : IO.Ref (Std.HashMap Name (Array Nat))) : IO (Array Nat) := do
  if !loc n then return #[]
  if let some r := (← memo.get)[n]? then return r
  memo.modify (·.insert n #[])  -- in progress: a cycle contributes nothing
  let some ci := env.find? n | return #[]
  let mut acc : Array Nat := match tgt n with | some i => #[i] | none => #[]
  -- a theorem's proof is not followed; its statement is
  let ds := match ci with | .thmInfo _ => ci.type.getUsedConstants | _ => deps ci
  for c in ds do
    for i in (← reach env loc tgt c memo) do
      if !acc.contains i then acc := acc.push i
  memo.modify (·.insert n acc)
  return acc

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let tfile :: mods := args | IO.eprintln "usage"; return 2
  let targets := (((← IO.FS.readFile tfile).splitOn "\n").filter (· ≠ "")).toArray
  let env ← importModules (mods.toArray.map fun m => { module := m.toName }) {}
  let mn := env.header.moduleNames
  let isLocal (m : Name) : Bool :=
    let r := m.getRoot.toString
    r == "Proof" || r == "Spec" || r == "TrustedCode" || r == "GooseLang" || r == "Robustness" || r == "Net" || r == "Dsverify"
  let modIdx : Std.HashMap Name Nat := Id.run do
    let mut h := {}
    for i in [0:mn.size] do
      for n in env.header.moduleData[i]!.constNames do h := h.insert n i
    return h
  let tgt (n : Name) : Option Nat :=
    match modIdx[n]? with
    | none => none
    | some i =>
      if !isLocal mn[i]! then none else
      let s := n.toString
      targets.findIdx? fun t => s == t || s.endsWith ("." ++ t)
  let loc (n : Name) : Bool := match modIdx[n]? with | some i => isLocal mn[i]! | none => false
  let memo ← IO.mkRef ({} : Std.HashMap Name (Array Nat))
  for (n, ci) in env.constants.toList do
    let some i := modIdx[n]? | continue
    let m := mn[i]!
    let k := if ci matches .axiomInfo _ && isLocal m then "AXIOM"
      else if ci matches .thmInfo _ && mods.contains m.toString then "ROOT" else ""
    if k == "" || n.isInternalDetail then continue
    let hits ← reach env loc tgt n memo
    if !hits.isEmpty then
      IO.println s!"{k} {n} ({m}): {hits.toList.map (targets[·]!)}"
  return 0
