import Lean
/-!
Which axioms reach grpc's `EnableTracing` on the Lean side, and how (README.md, "The other axioms that state the package fact").

    lake env lean --run notes/axiom-review/enable-tracing/Walk.lean MODULE... [--ax=NAME]... [--root=NAME]...

From each axiom's type the walk follows every constant: definitions' and instances' bodies, the fields of structures and classes, the types of
theorems and axioms (not a proof), and two edges that Lean does not have because Goose calls by name: a Go function's name `f` to its body
`f.impl`, and a Go type `T.ty` to `T.TypeAssumptions`, whose fields are its methods' bodies. A class of a package (`P.Assumptions`) has the
bodies of all its functions as fields. So it follows a call from body to body, over all packages, and more than any call can reach.

It looks for whoever mentions a constant named `EnableTracing`; and, in a second walk that does not follow the packages' classes (they have every
function, called or not), for grpc's trace functions `newTrace` and `newTraceEventLog`, which grpc calls only where it read `true`. One mention is kept apart, and
only that one: the package fact `grpcInit`, which says what the variable holds. The rest of `grpcInit` is followed. Without --ax: every axiom of
the repository whose walk meets `grpcInit`. `--root`: other constants, as controls.
-/
open Lean

def lib : List Name := [`Init, `Std, `Lean, `Lake, `Iris, `Batteries, `Qq, `Mathlib]
def last (n : Name) : String := match n with | .str _ s => s | _ => ""
def isFact (n : Name) : Bool := last n == "grpcInit"
def isVar (n : Name) : Bool := last n == "EnableTracing"
/-- grpc's `newTrace`, `newTraceEventLog` and their bodies -/
def isTrace (n : Name) : Bool :=
  let m := if last n == "impl" then n.getPrefix else n
  (last m == "newTrace" || last m == "newTraceEventLog") && last m.getPrefix == "grpc"

variable (env : Environment)
def libConst (n : Name) : Bool := match env.getModuleIdxFor? n with
  | some i => lib.contains (env.header.moduleNames[i.toNat]!).getRoot
  | none => false

def next (n : Name) : Array Name := Id.run do
  let some c := env.find? n | return #[]
  let mut ds := c.type.getUsedConstants
  match c with
  | .defnInfo x => ds := ds ++ x.value.getUsedConstants
  | .opaqueInfo x => ds := ds ++ x.value.getUsedConstants
  | .inductInfo x => ds := ds ++ x.ctors.toArray
  | _ => pure ()
  if env.contains (n ++ `impl) then ds := ds.push (n ++ `impl)
  if last n == "ty" then
    let t := n.getPrefix ++ `TypeAssumptions
    if env.contains t then ds := ds.push t
  return ds

structure R where
  seen : Std.HashMap Name Name := {}
  fact : Bool := false            -- grpcInit was met
  hits : Array Name := #[]        -- targets, by any other way than grpcInit's own mention

/-- `calls`: look for the trace functions, and do not follow a package's class: it has every function of the package, called or not. -/
def walk (r : Name) (calls := false) : R := Id.run do
  let mut s : R := { seen := ({} : Std.HashMap Name Name).insert r r }
  let mut q := #[r]; let mut i := 0
  while h : i < q.size do
    let n := q[i]; i := i + 1
    if isFact n then s := { s with fact := true }
    for d in next env n do
      if calls && last d == "Assumptions" then continue
      if if calls then isTrace d else isVar d then
        if isFact n && isVar d then continue
        unless s.seen.contains d do s := { s with seen := s.seen.insert d n, hits := s.hits.push d }
        continue
      if libConst env d then continue
      unless s.seen.contains d do s := { s with seen := s.seen.insert d n }; q := q.push d
  return s

def path (s : R) (n : Name) : String := Id.run do
  let mut p := toString n; let mut c := n; let mut k := 0
  while k < 200 && s.seen.getD c c != c do c := s.seen.getD c c; p := toString c ++ "\n      > " ++ p; k := k + 1
  return p

def noBody (n : Name) : Bool := last n == "impl" && match env.find? n with
  | some (.opaqueInfo _) | some (.axiomInfo _) => true
  | _ => false

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let mods := (args.filter (!·.startsWith "--")).toArray.map String.toName
  let opt (o : String) := args.filterMap fun a => (a.dropPrefix? o).map (·.toString)
  let env ← importModules (mods.map fun m => { module := m, importAll := true }) {} (loadExts := true)
  let ends (n : Name) (x : String) : Bool := ("." ++ n.toString).endsWith ("." ++ x)
  let axo := opt "--ax="; let ro := opt "--root="
  let mut axs : Array Name := #[]; let mut roots : Array Name := #[]; let mut who : Array String := #[]; let mut tot := 0
  for (n, c) in env.constants.toList do
    if libConst env n then continue
    if ro.any (ends n) then roots := roots.push n
    if let .axiomInfo _ := c then
      if (`Perennial).isPrefixOf n then
        tot := tot + 1
        if axo.isEmpty || axo.any (ends n) then axs := axs.push n
    let v := match c with | .defnInfo x => x.value.getUsedConstants | .opaqueInfo x => x.value.getUsedConstants | _ => #[]
    let m := (v ++ c.type.getUsedConstants).filter fun d => isVar d || isTrace d
    if !m.isEmpty && !n.isInternalDetail && last n != "mk" && !isTrace n then
      who := who.push s!"  {(m.map last).toList.eraseDups}, {if c.isTheorem then "a theorem's statement" else "a definition"}: {n}"
  let srt (a : Array Name) := a.qsort fun x y => x.toString < y.toString
  IO.println s!"{tot} axioms in the modules; who mentions the variable or a trace function (by a body or a type):"
  for w in who.qsort (· < ·) do IO.println w
  let mut k := 0; let mut bad := 0
  let mut dark : Std.HashSet Name := {}
  for n in srt axs do
    let s := walk env n
    unless s.fact || !axo.isEmpty do continue
    k := k + 1
    let bodies := s.seen.fold (fun a c _ => if last c == "impl" && !noBody env c then a + 1 else a) 0
    let none := s.seen.fold (fun a c _ => if noBody env c then a.push c else a) (#[] : Array Name)
    for x in none do dark := dark.insert x
    IO.println s!"AX {n}: the fact {if s.fact then "yes" else "no"}; {s.seen.size} constants, {bodies} Go bodies, {none.size} without a body; reaches by another way: {s.hits.size}"
    for h in s.hits do bad := 1; IO.println s!"      {path s h}"
    let s := walk env n (calls := true)
    unless s.hits.isEmpty do bad := 1
    IO.println s!"      trace functions, by calls: {s.hits.size} ({s.seen.size} constants)"
    for h in s.hits do IO.println s!"      {path s h}"
  for n in srt roots do
    for (s, w) in [(walk env n, "the variable, but in the fact"), (walk env n (calls := true), "a trace function by calls")] do
      IO.println s!"CONTROL {n}: {s.seen.size} constants; reaches {w}: {s.hits.size}"
      for h in s.hits do IO.println s!"      {path s h}"
  IO.println s!"{k} axioms listed; {if bad == 1 then "SOME REACH IT" else "none reaches it but through the fact"}"
  return bad
