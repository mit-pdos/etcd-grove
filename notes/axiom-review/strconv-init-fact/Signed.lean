import Lean
open Lean
/-! Signed walk. usage: --run Signed.lean TARGET MODULE ROOT... (ROOT `axioms`: the axioms named in the file .x/want)
sign + : a stronger fact makes the statement claim more; - : assume more; 0 : both (invariants, unknown heads).
have = the server/package fact that contains TARGET is already required (an enclosing antecedent holds it). -/
structure St where
  env : Environment
  R : Std.HashMap Name Bool := {}
  memo : Std.HashSet (UInt64 × Int × Bool) := {}
  out : Array (Int × Bool × String × List Name) := #[]
  steps : Nat := 0
abbrev M := StateT St IO
def uses (ci : ConstantInfo) : Array Name := Id.run do
  let mut cs := ci.type.getUsedConstants
  match ci with
  | .defnInfo d => cs := cs ++ d.value.getUsedConstants
  | .opaqueInfo d => cs := cs ++ d.value.getUsedConstants
  | .inductInfo d => cs := cs ++ d.ctors.toArray
  | _ => pure ()
  cs
/-- the constants that reach the target: reverse closure over the environment's cone of the roots -/
def reachSet (env : Environment) (roots : Array Name) (isT : Name → Bool) : Std.HashMap Name Bool := Id.run do
  let mut rev : Std.HashMap Name (Array Name) := {}
  let mut seen : Std.HashSet Name := {}
  let mut st := roots
  for r in roots do seen := seen.insert r
  let mut ts : Array Name := #[]
  while st.size > 0 do
    let n := st.back!; st := st.pop
    if isT n then ts := ts.push n
    let some ci := env.find? n | continue
    for c in uses ci do
      rev := rev.insert c ((rev.getD c #[]).push n)
      unless seen.contains c do seen := seen.insert c; st := st.push c
  let mut R : Std.HashMap Name Bool := {}
  st := ts
  for t in ts do R := R.insert t true
  while st.size > 0 do
    let n := st.back!; st := st.pop
    for p in rev.getD n #[] do
      unless R.contains p do R := R.insert p true; st := st.push p
  R
def hits (R : Std.HashMap Name Bool) (e : Expr) : Bool := (e.find? fun x => match x with | .const n _ => R.contains n | _ => false).isSome
def last (n : Name) : String := match n with | .str _ s => s | _ => ""
def mono : List String := ["sep","and","or","exists","forall","later","persistently","intuitionistically","affinely","absorbingly","named","bupd","fupd","laterN","except0","EmpValid","And","Or","Exists","plainly","wp","cofix","iprop","is_except0","BUpd","FUpd","intuitionisticallyIf","persistentlyIf","affinelyIf"]
def leafs : List String := ["isPkgInit","isPkgInitWrap","isPkgInitSome"]
def isBI (n : Name) : Bool := (`Iris).isPrefixOf n || n.getPrefix.isAnonymous || (n.toString.splitOn "named").length > 1
partial def whnfHead (env : Environment) (e : Expr) (fuel : Nat) : Expr :=
  if fuel == 0 then e else
  let e := e.headBeta
  match e with
  | .mdata _ b => whnfHead env b (fuel-1)
  | .letE _ _ v b _ => whnfHead env (b.instantiate1 v) (fuel-1)
  | .proj _ i b =>
    let b' := whnfHead env b (fuel-1)
    match b'.getAppFn with
    | .const c _ => match env.find? c with
      | some (.ctorInfo ci) => whnfHead env (b'.getAppArgs[ci.numParams + i]!) (fuel-1)
      | _ => e
    | _ => e
  | _ => match e.getAppFn with
    | .const c us => match env.find? c with
      | some (.defnInfo d) => whnfHead env ((d.value.instantiateLevelParams d.levelParams us).beta e.getAppArgs) (fuel-1)
      | _ => e
    | .proj .. =>
      let f := whnfHead env e.getAppFn (fuel-1)
      if f == e.getAppFn then e else whnfHead env (f.beta e.getAppArgs) (fuel-1)
    | _ => e
partial def provides (e0 : Expr) (fuel : Nat) : M Bool := do
  if fuel == 0 then return false
  let s ← get
  let e := e0.headBeta
  unless hits s.R e do return false
  match e with
  | .mdata _ b => provides b (fuel-1)
  | .lam _ _ b _ => provides b (fuel-1)
  | .letE _ _ v b _ => provides (b.instantiate1 v) (fuel-1)
  | _ => match e.getAppFn with
    | .const c us =>
      let l := last c
      if leafs.contains l then return true
      if ["sep","and","exists","later","persistently","intuitionistically","affinely","named"].contains l && isBI c then
        for a in e.getAppArgs do if ← provides a (fuel-1) then return true
        return false
      if ["wand","imp","or","forall","inv","wp","Entails"].contains l then return false
      match s.env.find? c with
      | some (.defnInfo d) => provides ((d.value.instantiateLevelParams d.levelParams us).beta e.getAppArgs) (fuel-1)
      | _ => return false
    | _ => return false
partial def walk (e0 : Expr) (sg : Int) (hv : Bool) (path : List Name) : M Unit := do
  let e := e0.headBeta
  let s ← get
  unless hits s.R e do return
  let k := (e.hash, sg, hv)
  if s.memo.contains k then return
  set { s with memo := s.memo.insert k, steps := s.steps + 1 }
  if s.steps > 3000000 then
    modify fun s => { s with out := s.out.push (0, hv, "FUEL", path) }; return
  let emit (sg : Int) (w : String) : M Unit := modify fun s => { s with out := s.out.push (sg, hv, w, path) }
  match e with
  | .mdata _ b => walk b sg hv path
  | .lam _ _ b _ => walk b sg hv path
  | .letE _ _ v b _ => walk (b.instantiate1 v) sg hv path
  | .forallE _ t b _ => walk t (-sg) hv path; walk b sg (hv || (← provides t 40)) path
  | .proj _ i b =>
    let e' := whnfHead s.env e 200
    if e' == e then do emit 0 s!"proj {i}"; walk b 0 hv path else walk e' sg hv path
  | _ =>
    let args := e.getAppArgs
    match e.getAppFn with
    | .const c us =>
      let l := last c
      if leafs.contains l then
        emit sg s!"{(e.find? fun x => match x with | .const n _ => s.R.contains n | _ => false).getD e |>.constName!}"
      else if (["wand","imp"].contains l && isBI c) || l == "Entails" then
        let n := args.size
        let P := args[n-2]!; let Q := args[n-1]!
        walk P (-sg) hv path
        walk Q sg (hv || (← provides P 60)) path
      else if (["iff","wandIff","BiEntails","Iff","Eq","HEq","inv","Internal"].contains l) then
        for a in args do walk a 0 hv (c :: path)
      else if (mono.contains l && isBI c) || (l.splitOn "bigSep").length > 1 || (l.splitOn "bigOp").length > 1 || (l.splitOn "bigAnd").length > 1 || (l.splitOn "bigOr").length > 1 || l == "casesOn" || l == "ite" || l == "dite" then
        for a in args do walk a sg hv path
      else match s.env.find? c with
        | some (.defnInfo d) =>
          match s.env.getProjectionFnInfo? c with
          | some _ =>
            let e' := whnfHead s.env e 200
            if e' == e then do emit 0 s!"field {c}"; for a in args do walk a 0 hv (c :: path) else walk e' sg hv (c :: path)
          | none => walk ((d.value.instantiateLevelParams d.levelParams us).beta args) sg hv (c :: path)
        | some (.recInfo _) => for a in args do walk a 0 hv (c :: path)
        | some (.ctorInfo _) | some (.inductInfo _) => for a in args do walk a 0 hv (c :: path)
        | _ => emit 0 s!"head {c}"; for a in args do walk a 0 hv (c :: path)
    | f => walk f 0 hv path; for a in args do walk a 0 hv path
unsafe def main (args : List String) : IO Unit := do
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let tg := args[0]!; let m := args[1]!.toName; let roots := args.drop 2
  let env ← importModules #[{ module := m }] {} (loadExts := true) (level := .private)
  let some ix := env.getModuleIdx? m | throw <| IO.userError "no module"
  let want := (← IO.FS.lines ".x/want").foldl (fun (s : Std.HashSet String) x => s.insert x) {}
  let names := (env.header.moduleData[ix.toNat]!).constNames.filter fun n =>
    if roots == ["axioms"] then (match env.find? n with | some (.axiomInfo _) => want.contains n.toString | _ => false) else roots.contains n.toString
  let R := reachSet env names (·.toString == tg)
  for n in names do
    let some ci := env.find? n | continue
    let e := match ci with | .defnInfo d => d.value | _ => ci.type
    let (_, s) ← (walk e 1 false [n]).run { env, R }
    let mut seen : Std.HashSet String := {}
    let c := fun (p : Int × Bool × String × List Name → Bool) => (s.out.filter p).size
    IO.println s!"ROOT {n} steps {s.steps} claims-more {c fun (s,h,_,_) => s == 1 && !h} both {c fun (s,h,_,_) => s == 0 && !h} assumes-more {c fun (s,h,_,_) => s == -1 && !h} neutral {c fun (_,h,_,_) => h}"
    for (sg, h, w, p) in s.out do
      let t := s!"LEAF {n} sign {sg} have {h} {w} VIA {(p.take 30).reverse}"
      let key := s!"{sg}{h}{w}{p.take 3}"
      unless seen.contains key do seen := seen.insert key; IO.println t
