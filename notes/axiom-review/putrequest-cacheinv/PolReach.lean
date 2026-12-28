import Lean
open Lean
/-! **Replaced by `etc/polwalk.py` (`etc/PolWalk.lean`, 2026-12-24)**, which counts an invariant's body at both signs: this walk
gives it the invariant's sign, so its `-` under an `inv` or a lock is really ±. Kept for the reviews that cite its output.

Which exported statements and axioms mention a predicate, in which direction, and through what
(`notes/axiom-review/putrequest-cacheinv.md`; run by `polrun.py` beside it). Not part of the development.

From the type of every axiom of this repository and of every theorem of a `Results`, `TopLevelRobustness`,
`TopLevelDefs` or `Adequacy*` module given, definitions are unfolded down to the target predicate. An occurrence is
negative (`-`) under an odd number of premises (the domains of `→`/`∀`, the left sides of `-∗`, `→`, `⊢`), positive (`+`)
under an even number, and `±` under `=`/`↔`.

The *entry* of an occurrence is the outermost definition on the way to it that is an `IProp`-valued predicate, or a
`Prop` used as a premise (a callee's spec, a law), or one of the `--stop=` constants (the wire models). One line is
printed for every (entry, sign of the entry, sign of the target), with one path as witness: so every entry is listed,
not every path below it.
args: MODULE... --tg=CONST... --stop=CONST... -/

inductive Pol | pos | neg | both deriving BEq, Hashable, Repr, Inhabited
def Pol.flip : Pol → Pol | .pos => .neg | .neg => .pos | .both => .both
def Pol.str : Pol → String | .pos => "+" | .neg => "-" | .both => "±"

def lastStr (n : Name) : String := match n with | .str _ s => s | _ => ""
/-- Definitions of every module but Lean's, Iris's and the libraries' are unfolded. -/
def unfoldable (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => true
  | some ix =>
    let r := (env.header.moduleNames[ix.toNat]!).getRoot
    !([`Init, `Std, `Lean, `Iris, `Batteries, `Qq, `Mathlib].contains r)
def isFlip2 (n : Name) : Bool :=   -- binary op whose first explicit arg is negative
  let s := lastStr n
  (s == "wand" || s == "imp" || s == "entails" || s == "Entails") && (n.toString.splitOn "BI").length > 1
def isBoth (n : Name) : Bool := n == ``Eq || n == ``Iff || n == ``HEq || n == ``Ne ||
  ((lastStr n == "iff" || lastStr n == "wandIff" || lastStr n == "wand_iff") && (n.toString.splitOn "BI").length > 1)

abbrev Key := Name × Pol × Option (Name × Pol)
structure St where
  seen : Std.HashSet Key := {}
  parent : Std.HashMap Key Key := {}
  hits : Array Key := #[]

partial def codom : Expr → Expr
  | .forallE _ _ b _ => codom b
  | .mdata _ b => codom b
  | .letE _ _ _ b _ => codom b
  | e => e
/-- Does a constant start an entry when met at polarity `p`? -/
def isEntry (env : Environment) (stop : Std.HashSet Name) (n : Name) (p : Pol) : Bool :=
  stop.contains n || match env.find? n with
  | some ci => let c := codom ci.type
    (match c.getAppFn with | .const m _ => lastStr m == "IProp" | _ => false) || (c.isProp && p != .pos)
  | none => false
def mkKey (env : Environment) (stop : Std.HashSet Name) (from_ : Key) (n : Name) (p : Pol) : Key :=
  (n, p, match from_.2.2 with | some e => some e | none => if isEntry env stop n p then some (n, p) else none)

mutual
partial def walk (env : Environment) (stop : Std.HashSet Name) (tg R : Std.HashSet Name)
    (from_ : Key) (e : Expr) (p : Pol) : StateT St IO Unit := do
  match e with
  | .forallE _ t b _ => walk env stop tg R from_ t p.flip; walk env stop tg R from_ b p
  | .lam _ t b _ => walk env stop tg R from_ t p; walk env stop tg R from_ b p
  | .letE _ t v b _ => walk env stop tg R from_ t p; walk env stop tg R from_ v p; walk env stop tg R from_ b p
  | .mdata _ b => walk env stop tg R from_ b p
  | .proj _ _ b => walk env stop tg R from_ b p
  | .const n _ => visit env stop tg R from_ n p
  | .app .. =>
    let f := e.getAppFn; let args := e.getAppArgs
    match f with
    | .const n lvls =>
      -- a definition applied to an argument that names a target is unfolded with its arguments
      -- substituted (beta), so the target is walked at its polarity inside the body, not at the application's
      let argHit := args.any fun a => a.getUsedConstants.any tg.contains
      match (if argHit && unfoldable env n then env.find? n else none) with
      | some (.defnInfo d) =>
        let k := mkKey env stop from_ n p
        unless (← get).parent.contains k do modify fun s => { s with parent := s.parent.insert k from_ }
        walk env stop tg R k ((d.value.instantiateLevelParams d.levelParams lvls).beta args) p
      | _ =>
        visit env stop tg R from_ n p
        if isFlip2 n && args.size ≥ 2 then
          -- the last two arguments are the operands
          for i in [0:args.size] do
            let q := if i == args.size - 2 then p.flip else p
            walk env stop tg R from_ args[i]! q
        else if isBoth n then
          for a in args do walk env stop tg R from_ a .both
        else for a in args do walk env stop tg R from_ a p
    | _ => walk env stop tg R from_ f p; for a in args do walk env stop tg R from_ a p
  | _ => pure ()
partial def visit (env : Environment) (stop : Std.HashSet Name) (tg R : Std.HashSet Name)
    (from_ : Key) (n : Name) (p : Pol) : StateT St IO Unit := do
    unless R.contains n do return
    let k := mkKey env stop from_ n p
    if (← get).seen.contains k then return
    modify fun s => { s with seen := s.seen.insert k, parent := s.parent.insert k from_ }
    if tg.contains n then modify fun s => { s with hits := s.hits.push k }; return
    unless unfoldable env n do return
    match env.find? n with
    | some (.defnInfo d) => walk env stop tg R k d.value p
    | some (.inductInfo i) => for c in i.ctors do
        if let some cc := env.find? c then walk env stop tg R k cc.type p
    | some (.opaqueInfo d) => walk env stop tg R k d.value p
    | _ => pure ()
end

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let mods := (args.filter (!·.startsWith "--")).toArray.map String.toName
  let tgs := args.filterMap fun a => (a.dropPrefix? "--tg=").map (·.toString.toName)
  let stop : Std.HashSet Name := (args.filterMap fun a => (a.dropPrefix? "--stop=").map (·.toString.toName)).foldl (·.insert ·) {}
  let env ← importModules (mods.map fun m => { module := m, importAll := true }) {} (loadExts := true)
  let tg : Std.HashSet Name := tgs.foldl (·.insert ·) {}
  let mut full : Array Name := #[]
  let names := env.header.moduleNames
  let allc := env.constants.fold (init := #[]) fun acc n ci => acc.push (n, ci)
  for (n, ci) in allc do
    let some ix := env.getModuleIdxFor? n | continue
    let m := names[ix.toNat]!
    let ms := m.toString
    if ms.startsWith "Perennial" || ms.startsWith "Iris" || ms.startsWith "Lean" || ms.startsWith "Init" || ms.startsWith "Std" then continue
    match ci with
    | .axiomInfo _ => full := full.push n
    | .thmInfo _ => if (lastStr m == "TopLevelRobustness" || lastStr m == "TopLevelDefs" || lastStr m == "Results" || ((lastStr m).splitOn "Adequacy").length > 1) && !n.isInternal then full := full.push n
    | _ => pure ()
  let nax := (full.filter fun n => match env.find? n with | some (.axiomInfo _) => true | _ => false).size
  IO.println s!"roots {full.size} axioms {nax}; targets found {tgs.map fun t => (t, (env.find? t).isSome)}; stops found {stop.toList.map fun t => (t, (env.find? t).isSome)}"
  -- the constants (unfoldable) whose bodies/types reach a target: least fixpoint over reverse edges
  let mut rev : Std.HashMap Name (Array Name) := {}
  for (n, ci) in allc do
    unless unfoldable env n do continue
    let es : Array Expr := match ci with
      | .defnInfo d => #[d.value]
      | .opaqueInfo d => #[d.value]
      | .inductInfo i => i.ctors.toArray.filterMap fun c => (env.find? c).map (·.type)
      | _ => #[]
    let mut us : Std.HashSet Name := {}
    for e in es do for u in e.getUsedConstants do us := us.insert u
    for u in us do rev := rev.insert u ((rev.getD u #[]).push n)
  let mut R : Std.HashSet Name := tg
  let mut q : Array Name := tgs.toArray
  let mut i := 0
  while i < q.size do
    let n := q[i]!; i := i + 1
    for m in rev.getD n #[] do
      unless R.contains m do R := R.insert m; q := q.push m
  let full0 := full.size
  full := full.filter fun n => match env.find? n with
    | some ci => ci.type.getUsedConstants.any R.contains
    | none => false
  IO.println s!"constants reaching a target {R.size}; roots whose statement does {full.size} of {full0}"
  for ax in full do
    let some ci := env.find? ax | IO.println s!"no {ax}"; continue
    let root : Key := (ax, Pol.pos, none)
    let ((), st) ← (walk env stop tg R root ci.type .pos).run {}
    unless st.hits.isEmpty do
      let k := match ci with | .axiomInfo _ => "AXIOM" | _ => "theorem"
      let md := (env.getModuleIdxFor? ax).map fun ix => env.header.moduleNames[ix.toNat]!
      IO.println s!"=== {k} {ax} [{md}]"
    for h in st.hits do
      let mut path := #[s!"{h.1}{h.2.1.str}"]; let mut cur := h
      while st.parent.contains cur && cur != root do
        cur := st.parent.get! cur; path := path.push s!"{cur.1}{cur.2.1.str}"
      let en := match h.2.2 with | some (e, q) => s!"{e}{q.str}" | none => "none"
      IO.println s!"  {h.2.1.str} via {en}: {" ← ".intercalate path.toList}"
  return 0
