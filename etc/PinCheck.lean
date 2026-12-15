/-
**The pin gate** (etcd-grove#94). Not part of the lakefile; run with

    lake env lean --run etc/PinCheck.lean --axioms=FILE [--fuel=N] MODULE...

normally through `etc/pin-check.py`, which takes the axioms from `.lake/tcb.json` and the module
groups from `etc/proof_roots.py`, and judges the output. One JSON object per line.

**What it guards.** An axiom is stated for every instance of the class arguments it takes, in
particular for every `go.Semantics`, whose `GoSemanticsFunctions` is the function table
(`functions f targs`, `methods t m`). A claim about a table entry that no class argument of the
axiom constrains is a claim about every possible body of that function, panicking ones included:
an instance that binds the entry to another body refutes the axiom (vasnesterov/etcd-grove
`Audit/NoGoSemantics.lean`; `notes/axiom-review/initpin-opaque-impl.md`). An entry is **pinned**
when some instance-implicit argument of the axiom is a class (a package's `Assumptions`, a type's
`TypeAssumptions`, `go.Semantics`, or `FuncUnfold`/`MethodUnfold` itself) that contains, directly
or through fields of class type, `FuncUnfold f targs body` (for `functions f targs`) or
`MethodUnfold t m body` (for `methods t m`). An explicit hypothesis that states the function's spec
does **not** pin it (coordinator-E, #94 7740193200: a hypothesis about an unpinned entry is the same
flaw one level up); such dependencies are reported apart (`where: "hyp"`).

**The walk.** For every axiom of `--axioms` present in the environment: its leading binders are
split into instance-implicit ones (the pins, from their classes' fields, recursively), explicit or
implicit `Prop` ones (hypotheses) and the rest (`∀ f ∈ [a, ...]` is expanded, one walk per element).
The binders, and every bound variable the walk goes under, are replaced by one dummy constant, so
that the terms it unfolds are closed and their dependencies cached across the walk and across axioms.
The hypotheses' types and the conclusion are walked for table references:
`GoSemanticsFunctions.functions _ f targs` (`@! f`), `GoSemanticsFunctions.methods _ t m`
(`r @!! t @!! m`), and the instructions `GoInstruction.FuncResolve f targs` and
`GoInstruction.MethodResolve t m` (in code the statement names: a `def` body such as a package's
`initialize'` or a `TrustedCode` model). Definitions are unfolded (their value, beta-reduced with the
arguments) when their body reaches one of those constants (`reaches`, transitively through
definitions; `Countable`'s term encodings excepted); `axiom`, `opaque` and theorem constants are
atoms. The walk keeps a polarity (`→`, `-∗`, `→` of Iris and `⊢` flip their left side), so a
dependency of the conclusion is either claimed (`concl`: positive somewhere) or only assumed (`pre`:
a precondition); one only in a hypothesis is `hyp`. A method of an interface type, or of a type the
walk cannot name (a bound variable), is a dynamic dispatch: reported as `dyn` (the method name
only). Past `--fuel` unfoldings of uncached terms the walk stops and notes `trunc`.

Keys: a function is its Go name (the string its constant unfolds to; both branches of an `if`) and
its type arguments; a method is its receiver type (`*pkg.T`, a `Named` type's Go name) and its name.
`?` is a part the walk cannot name: a generic pin (`∀ T, FuncUnfold f [T] _`) pins every
instantiation of its name.

Each dependency is also classified by its body's constant (`X.impl`, `T.M.impl`): `translated` (a
definition outside `TrustedCode`), `trusted` (in `TrustedCode`), `trusted-opaque` (an `opaque`), or
`names-only` (none). And for each `opaque` constant of type `val` the statement names (a goose
`X.init`, a trusted `X.impl`), whether a theorem `<axiom>_witness` exists (the design's model
obligation; informational).
-/
import Lean
open Lean Meta

structure Cfg where
  fuel : Nat := 20000

/-- Target constants. -/
def nFunctions : Name := `Perennial.GoSemanticsFunctions.functions
def nMethods : Name := `Perennial.GoSemanticsFunctions.methods
def nFuncResolve : Name := `Perennial.GoInstruction.FuncResolve
def nMethodResolve : Name := `Perennial.GoInstruction.MethodResolve
def nFuncUnfold : Name := `Perennial.FuncUnfold
def nMethodUnfold : Name := `Perennial.MethodUnfold
def targets : List Name := [nFunctions, nMethods, nFuncResolve, nMethodResolve]

/-- The value of a definition, at the given universe levels. -/
def defValue? (env : Environment) (c : Name) (lvls : List Level) : Option Expr :=
  match env.find? c with
  | some (.defnInfo d) => some (d.value.instantiateLevelParams d.levelParams lvls)
  | _ => none

/-- Unfold the head definition once, beta-reducing with the arguments. -/
def unfoldHead? (env : Environment) (e : Expr) : Option Expr :=
  match e.getAppFn with
  | .const c lvls => (defValue? env c lvls).map fun v => v.beta e.getAppArgs
  | _ => none

partial def natLit? : Expr → Option Nat
  | .lit (.natVal k) => some k
  | .mdata _ e => natLit? e
  | e =>
    if e.isAppOfArity ``OfNat.ofNat 3 then natLit? (e.getArg! 1) else none

/-- A `go!"..."` literal: the explicit list of `BitVec.ofNat 8 b`. -/
partial def bytesOf? (e : Expr) : Option (List UInt8) :=
  if e.isAppOfArity ``List.nil 1 then some []
  else if e.isAppOfArity ``List.cons 3 then do
    let hd := e.getArg! 1
    let b ← if hd.isAppOfArity ``BitVec.ofNat 2 then natLit? (hd.getArg! 1) else none
    let tl ← bytesOf? (e.getArg! 2)
    some (b.toUInt8 :: tl)
  else none

/-- The string a `GoString` term denotes, unfolding definitions (`Component := go!"..."`). -/
partial def strOf? (env : Environment) (e : Expr) (fuel : Nat := 8) : Option String :=
  match bytesOf? e.consumeMData with
  | some bs => some (String.fromUTF8! (ByteArray.mk bs.toArray))
  | none => if fuel = 0 then none else (unfoldHead? env e.consumeMData).bind (strOf? env · (fuel - 1))

/-- A list literal's elements. -/
partial def listElems? (e : Expr) : Option (List Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``List.nil 1 then some []
  else if e.isAppOfArity ``List.cons 3 then (listElems? (e.getArg! 2)).map (e.getArg! 1 :: ·)
  else none

/-- The explicit arguments of an application of a constant. -/
def explicitArgs (env : Environment) (e : Expr) : Array Expr := Id.run do
  let .const c _ := e.getAppFn | return e.getAppArgs
  let some ci := env.find? c | return e.getAppArgs
  let mut ty := ci.type
  let mut out := #[]
  for a in e.getAppArgs do
    match ty with
    | .forallE _ _ b bi =>
      if bi.isExplicit then out := out.push a
      ty := b
    | _ => out := out.push a
  return out

/-- A type, rendered: `Named s args` as its Go name `s` (with `[args]`), `PointerType t` as `*t`,
other constructors by name, definitions unfolded, anything else `?`. -/
partial def renderType (env : Environment) (e : Expr) (fuel : Nat := 12) : String :=
  let e := e.consumeMData
  match e.getAppFn with
  | .const c _ =>
    if c == `Perennial.go.GoType.Named then
      let args := e.getAppArgs
      if args.size < 2 then "?" else
      let s := (strOf? env args[args.size - 2]!).getD "?"
      match listElems? args[args.size - 1]! with
      | some [] => s
      | some ts => s ++ "[" ++ ", ".intercalate (ts.map (renderType env · fuel)) ++ "]"
      | none => s ++ "[?]"
    else if c == `Perennial.go.GoType.PointerType then
      "*" ++ renderType env e.appArg! fuel
    else match env.find? c with
      | some (.ctorInfo _) =>
        let xs := explicitArgs env e
        let short := c.componentsRev.head!.toString
        if xs.isEmpty then short else
        short ++ "(" ++ ", ".intercalate (xs.toList.map (renderArg env · fuel)) ++ ")"
      | some (.defnInfo _) =>
        if fuel = 0 then "?" else match unfoldHead? env e with
          | some e' => renderType env e' (fuel - 1)
          | none => "?"
      | _ => "?"
  | _ => "?"
where
  renderArg (env : Environment) (a : Expr) (fuel : Nat) : String :=
    match strOf? env a with
    | some s => "\"" ++ s ++ "\""
    | none => match natLit? a with
      | some k => toString k
      | none => match listElems? a with
        | some xs => "[" ++ ", ".intercalate (xs.map (renderArg env · fuel)) ++ "]"
        | none => renderType env a fuel

def isInterfaceType (env : Environment) (e : Expr) : Bool :=
  let r := renderType env e
  r.startsWith "InterfaceType" || r == "?"

def funcKey (env : Environment) (f targs : Expr) : String :=
  let n := (strOf? env f).getD "?"
  match listElems? targs with
  | some [] => n
  | some ts => n ++ "[" ++ ", ".intercalate (ts.map (renderType env ·)) ++ "]"
  | none => n ++ "[?]"

def methKey (env : Environment) (t m : Expr) : String :=
  renderType env t ++ "." ++ (strOf? env m).getD "?"

/-- Whether a definition's body reaches a target constant, transitively through definitions. -/
partial def reaches (env : Environment) (memo : IO.Ref (Std.HashMap Name Bool)) (c : Name) :
    IO Bool := do
  if targets.contains c then return true
  if let some b := (← memo.get)[c]? then return b
  memo.modify (·.insert c false)  -- cycles: assume no
  -- `Countable`'s encodings of GooseLang terms: `GoInstruction.ofTree` builds a `FuncResolve` of
  -- decoded leaves (data, not a call)
  if (env.getModuleIdxFor? c).any (fun i => env.header.moduleNames[i.toNat]! == `Perennial.GooseLang.Countable) then
    return false
  let r ← match env.find? c with
    | some (.defnInfo d) => do
      let mut r := false
      for c' in d.value.getUsedConstants do
        if ← reaches env memo c' then r := true; break
      pure r
    | _ => pure false
  memo.modify (·.insert c r)
  return r

/-- A pin: a function (`f`, its key) or method (`m`) a class field fixes, and its body's kind. -/
structure Pin where
  kind : String   -- "func" | "method"
  key : String
  impl : String   -- translated | trusted | trusted-opaque | ?
  via : Name      -- the class it was found in
deriving Inhabited

def modName (env : Environment) (c : Name) : Name :=
  match env.getModuleIdxFor? c with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

def implKind (env : Environment) (impl : Expr) : String :=
  let rec strip : Expr → Expr
    | .lam _ _ b _ => strip b
    | .mdata _ e => strip e
    | e => e
  match (strip impl).getAppFn with
  | .const c _ =>
    match env.find? c with
    | some (.opaqueInfo _) => "trusted-opaque"
    | some (.defnInfo _) =>
      if (modName env c).components.any (· == `TrustedCode) then "trusted" else "translated"
    | some (.axiomInfo _) => "trusted-opaque"
    | _ => "translated"
  | _ => "translated"

/-- A class type's own pins (its `FuncUnfold`/`MethodUnfold` fields, or itself if it is one)
and the classes of its other fields (the classes it contains: imported packages' `Assumptions`,
types' `TypeAssumptions`); memoized by the class's name. -/
abbrev ClassMemo := IO.Ref (Std.HashMap Name (Array Pin × Array Name))

def stripForalls : Expr → Expr
  | .forallE _ _ b _ => stripForalls b
  | .mdata _ e => stripForalls e
  | e => e

def unfoldPin? (env : Environment) (ty : Expr) : Option Pin :=
  let ty := stripForalls ty
  match ty.getAppFn with
  | .const c _ =>
    if c == nFuncUnfold || c == nMethodUnfold then
      let args := ty.getAppArgs
      if args.size < 3 then none else
      let a := args[args.size - 3]!; let b := args[args.size - 2]!; let impl := args[args.size - 1]!
      some (if c == nFuncUnfold then
        { kind := "func", key := funcKey env a b, impl := implKind env impl, via := c }
        else { kind := "method", key := methKey env a b, impl := implKind env impl, via := c })
    else none
  | _ => none

def classHead? (ty : Expr) : Option Name :=
  match (stripForalls ty).getAppFn with
  | .const c _ => some c
  | _ => none

def classDirect (env : Environment) (memo : ClassMemo) (c : Name) : IO (Array Pin × Array Name) := do
  if let some r := (← memo.get)[c]? then return r
  let mut pins := #[]; let mut subs := #[]
  if isStructure env c then
    if let some (.ctorInfo ci) := env.find? (getStructureCtor env c).name then
      let mut t := ci.type
      let mut i := 0
      while true do
        match t with
        | .forallE _ d b _ =>
          if i ≥ ci.numParams then
            match unfoldPin? env d with
            | some p => pins := pins.push { p with via := c }
            | none =>
              if let some c' := classHead? d then
                if isStructure env c' then subs := subs.push c'
          i := i + 1
          t := b
        | _ => break
  memo.modify (·.insert c (pins, subs))
  return (pins, subs)

/-- The pins of the given instance types: every pin of every class they contain, transitively. -/
structure PinSet where
  exact : Std.HashSet String := {}   -- `kind key`
  wild : Std.HashSet String := {}    -- `kind base` of the pins with a `?` (generic fields)
  base : Std.HashSet String := {}    -- `kind base` of every pin
  size : Nat := 0

def baseOf (key : String) : String := (key.splitOn "[").head!

def pinSet (env : Environment) (memo : ClassMemo) (tys : Array Expr) : IO PinSet := do
  let mut ps : PinSet := {}
  let mut seen : Std.HashSet Name := {}
  let mut todo : Array Name := #[]
  for t in tys do
    match unfoldPin? env t with
    | some p =>
      ps := { ps with exact := ps.exact.insert (p.kind ++ " " ++ p.key),
                      base := ps.base.insert (p.kind ++ " " ++ baseOf p.key), size := ps.size + 1 }
    | none => if let some c := classHead? t then todo := todo.push c
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    let (pins, subs) ← classDirect env memo c
    for p in pins do
      let b := p.kind ++ " " ++ baseOf p.key
      ps := { ps with exact := ps.exact.insert (p.kind ++ " " ++ p.key), base := ps.base.insert b,
                      wild := if p.key.contains '?' then ps.wild.insert b else ps.wild,
                      size := ps.size + 1 }
    for c' in subs do
      unless seen.contains c' do todo := todo.push c'
  return ps

/-- Whether the set pins an entry: its key exactly, or its name by a generic pin (`?` type
arguments: a `∀ T, FuncUnfold f [T] (impl T)` field), or any pin of the name for an entry whose
type arguments the walk could not name. -/
def PinSet.pins (ps : PinSet) (kind key : String) : Bool :=
  let b := kind ++ " " ++ baseOf key
  ps.exact.contains (kind ++ " " ++ key) || ps.wild.contains b ||
    (key.contains '?' && ps.base.contains b)

/-- A dependency found by a walk: the innermost constant whose body names it (its provenance),
the Lean constant of the function's body where one exists (`X.impl`, `T.M.impl`), and whether it
occurs at positive polarity (a claim of the statement) rather than only negatively (assumed: a
hypothesis, a precondition). -/
structure DepInfo where
  prov : String
  impl : Name
  pos : Bool
deriving Inhabited

abbrev DepSet := Std.HashMap (String × String) DepInfo

def DepSet.add (s : DepSet) (k : String × String) (d : DepInfo) : DepSet :=
  match s[k]? with
  | some d0 => if d.pos && !d0.pos then s.insert k { d0 with pos := true, prov := d.prov } else s
  | none => s.insert k d

structure Ctx where
  env : Environment
  rmemo : IO.Ref (Std.HashMap Name Bool)
  /-- The dependencies of a closed term the walk unfolded, at a polarity, shared across axioms. -/
  cache : IO.Ref (Std.HashMap (Expr × Bool) (DepSet × Bool))
  fuel : IO.Ref Nat
  trunc : IO.Ref Bool
  opaqueVals : IO.Ref (Std.HashSet Name)
  /-- unfoldings per constant (`--stats`) -/
  stats : IO.Ref (Std.HashMap Name Nat)

/-- `∀ x, x ∈ [a, b, ...] → P x`: the list literal and the body `P` (with `x` as `bvar 1`, the
membership proof `bvar 0`). -/
def memForall? (b : Expr) : Option (List Expr × Expr) :=
  match b.consumeMData with
  | .forallE _ h body _ =>
    let h := h.consumeMData
    if h.isAppOfArity ``Membership.mem 5 then
      let args := h.getAppArgs
      let (coll, elem) := (args[3]!, args[4]!)
      if elem == .bvar 0 && !coll.hasLooseBVar 0 then
        (listElems? (coll.lowerLooseBVars 1 1)).map (·, body)
      else none
    else none
  | _ => none

/-- The Lean constant of a function's body: `f`'s head constant `X` gives `X.impl`. -/
def funcImplName (f : Expr) : Name :=
  match f.getAppFn with
  | .const c _ => c.str "impl"
  | _ => .anonymous

/-- `T.M.impl` for a method `M` of `T` or `*T` (`T.ty`'s namespace). -/
partial def methImplName (env : Environment) (t m : Expr) : Name :=
  let t := t.consumeMData
  if t.isAppOf `Perennial.go.GoType.PointerType then methImplName env t.appArg! m else
  match t.getAppFn, strOf? env m with
  | .const c _, some ms => if c.isStr && c.getString! == "ty" then (c.getPrefix.str ms).str "impl"
                           else .anonymous
  | _, _ => .anonymous

/-- What every bound variable is instantiated with before the walk goes under its binder (and the
axiom's own binders): so that the terms the walk unfolds are closed, and their dependencies cached
across the walk and across axioms. It names nothing, so a key part that depends on a bound
variable is `?`. -/
def dummy : Expr := mkConst `_pinCheckVar

/-- The alternatives of a name: both branches of an `if` (`fileutil.lockFn ofd`). -/
partial def branches (e : Expr) : List Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``ite 5 then branches (e.getArg! 3) ++ branches (e.getArg! 4)
  else [e]

def nWand : Name := `Iris.BI.BIBase.wand
def nImp : Name := `Iris.BI.BIBase.imp
def nEntails : Name := `Iris.BI.BIBase.Entails
def nForall : Name := `Iris.BI.BIBase.forall
def nExists : Name := `Iris.BI.BIBase.exists

partial def walk (cx : Ctx) (acc : IO.Ref DepSet) (seen : IO.Ref (Std.HashSet (Expr × Bool)))
    (prov : String) (pos : Bool) (e : Expr) : IO Unit := do
  if (← seen.get).contains (e, pos) then return
  seen.modify (·.insert (e, pos))
  let env := cx.env
  let add (kind key : String) (impl : Name) : IO Unit :=
    acc.modify (·.add (kind, key) { prov, impl, pos })
  let go := walk cx acc seen prov pos
  let neg := walk cx acc seen prov (!pos)
  match e with
  | .forallE _ d b _ =>
    neg d
    match memForall? b with
    | some (xs, body) =>
      -- `∀ x ∈ [a, ...], P x`: walk `P a`, ... (the membership proof instantiated by a dummy)
      for x in xs do go (body.instantiate #[dummy, x])
    | none => go (b.instantiate1 dummy)
  | .lam _ d b _ => go d; go (b.instantiate1 dummy)
  | .letE _ t v b _ => go t; go v; go (b.instantiate1 v)
  | .mdata _ e => go e
  | .proj _ _ e => go e
  | .app .. | .const .. =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    match fn with
    | .const c _ =>
      let n := args.size
      if (c == nWand || c == nImp || c == nEntails) && n ≥ 2 then
        for a in args[:n-2] do go a
        neg args[n-2]!; go args[n-1]!; return
      if (c == nForall || c == nExists) then
        for a in args do go a
        return
      if c == nFunctions && n ≥ 4 then
        for f in branches args[2]! do add "func" (funcKey env f args[3]!) (funcImplName f)
      else if c == nMethods && n ≥ 4 then
        let t := args[2]!
        if isInterfaceType env t then add "dyn" ("." ++ (strOf? env args[3]!).getD "?") .anonymous
        else add "method" (methKey env t args[3]!) (methImplName env t args[3]!)
      else if c == nFuncResolve && n ≥ 2 then
        for f in branches args[n-2]! do add "func" (funcKey env f args[n-1]!) (funcImplName f)
      else if c == nMethodResolve && n ≥ 2 then
        let t := args[n-2]!
        if isInterfaceType env t then add "dyn" ("." ++ (strOf? env args[n-1]!).getD "?") .anonymous
        else add "method" (methKey env t args[n-1]!) (methImplName env t args[n-1]!)
      match env.find? c with
      | some (.opaqueInfo oi) =>
        if oi.type.getForallBody.consumeMData.getAppFn.isConstOf `Perennial.val then cx.opaqueVals.modify (·.insert c)
      | _ => pure ()
      let unfolded ← if targets.contains c then pure false else do
        if ← reaches env cx.rmemo c then
          match unfoldHead? env e with
          | none => pure false
          | some e' =>
            cx.stats.modify fun m => m.insert c (m.getD c 0 + 1)
            if !e.hasLooseBVars && !e.hasFVar then
              let found ← match (← cx.cache.get)[(e, pos)]? with
                | some r => pure (some r)
                | none =>
                  if (← cx.fuel.get) = 0 then cx.trunc.set true; pure none
                  else
                    cx.fuel.modify (· - 1)
                    let acc' ← IO.mkRef ({} : DepSet)
                    let seen' ← IO.mkRef ({} : Std.HashSet (Expr × Bool))
                    let t0 ← cx.trunc.get
                    cx.trunc.set false
                    walk cx acc' seen' c.toString pos e'.headBeta
                    let r := (← acc'.get, ← cx.trunc.get)
                    cx.trunc.set (t0 || r.2)
                    -- a truncated walk is not cached (a later walk may have fuel left)
                    unless r.2 do cx.cache.modify (·.insert (e, pos) r)
                    pure (some r)
              match found with
              | some (ds, tr) =>
                if tr then cx.trunc.set true
                for (k, d) in ds do acc.modify (·.add k d)
                pure true
              | none => pure false
            else
              if (← cx.fuel.get) = 0 then cx.trunc.set true; pure false
              else
                cx.fuel.modify (· - 1)
                walk cx acc seen c.toString pos e'.headBeta; pure true
        else pure false
      unless unfolded do
        for a in args do go a
    | _ =>
      go fn
      for a in args do go a
  | _ => pure ()

def runMeta (env : Environment) (x : MetaM α) : IO α := do
  let opts : Options := ({} : Options) |>.insert `maxRecDepth (.ofNat 100000)
  let ctx : Core.Context := { fileName := "<pin-check>", fileMap := default, options := opts,
                              maxHeartbeats := 0 }
  let (a, _) ← (x.run' {} {}).toIO ctx { env }
  return a

/-- The leading binders of a type: instance class types, hypothesis types, other binder types and
the conclusion; a hypothesis `x ∈ [a, ...]` on a binder `x` is not a hypothesis but a range: the
others and the conclusion are given once per element (`∀ f ∈ [init.«0»], ...`). -/
def splitBinders (env : Environment) (ty : Expr) :
    IO (Array Expr × List (Array Expr × Array Expr × Expr)) :=
  runMeta env do
    forallTelescope ty fun xs concl => do
      let mut inst := #[]; let mut hyps := #[]; let mut other := #[]
      let mut ranges : Array (FVarId × List Expr) := #[]
      for x in xs do
        let d ← x.fvarId!.getDecl
        let t := d.type.consumeMData
        if d.binderInfo.isInstImplicit then inst := inst.push d.type
        else if t.isAppOfArity ``Membership.mem 5 && (t.getArg! 4).isFVar &&
            (listElems? (t.getArg! 3)).isSome then
          ranges := ranges.push ((t.getArg! 4).fvarId!, (listElems? (t.getArg! 3)).get!)
        else if ← isProp d.type then hyps := hyps.push d.type
        else other := other.push d.type
      -- one instantiation per choice of the ranges' elements (in practice at most one range)
      let mut insts : List (Array Expr × Array Expr × Expr) := [(hyps, other, concl)]
      for (fv, elems) in ranges do
        insts := insts.flatMap fun (h, o, c) => elems.map fun el =>
          (h.map (·.replaceFVarId fv el), o.map (·.replaceFVarId fv el), c.replaceFVarId fv el)
      -- the binders as the dummy (the walk's terms closed); the classes keep their fvars
      let ds := xs.map fun _ => dummy
      let cl (e : Expr) := e.replaceFVars xs ds
      return (inst, insts.map fun (h, o, c) => (h.map cl, o.map cl, cl c))

/-- How a function's body is given: by the kind of its `impl` constant. -/
def implOf (env : Environment) (n : Name) : String :=
  match env.find? n with
  | some (.opaqueInfo _) => "trusted-opaque"
  | some (.axiomInfo _) => "trusted-opaque"
  | some (.defnInfo _) =>
    if (modName env n).components.any (· == `TrustedCode) then "trusted" else "translated"
  | _ => "names-only"

def checkAxiom (cx : Ctx) (fuel : Nat) (cmemo : ClassMemo)
    (n : Name) : IO Json := do
  let env := cx.env
  let some ci := env.find? n | return Json.mkObj [("t", "absent"), ("name", n.toString)]
  let t0 ← IO.monoMsNow
  let (inst, insts) ← splitBinders env ci.type
  let pins ← pinSet env cmemo inst
  cx.fuel.set fuel; cx.trunc.set false; cx.opaqueVals.set {}
  let accH ← IO.mkRef ({} : DepSet)
  let accC ← IO.mkRef ({} : DepSet)
  let seenH ← IO.mkRef ({} : Std.HashSet (Expr × Bool))
  let seenC ← IO.mkRef ({} : Std.HashSet (Expr × Bool))
  for (hyps, other, concl) in insts do
    for h in hyps do walk cx accH seenH "" true h
    for o in other do walk cx accC seenC "" false o
    walk cx accC seenC "" true concl
  let dC ← accC.get
  let dH ← accH.get
  -- where: `concl` (a claim: positive in the conclusion), `hyp` (in an explicit hypothesis, not
  -- claimed), `pre` (only negative in the conclusion: a precondition, not in a hypothesis)
  let mut all : Array ((String × String) × DepInfo × String) := #[]
  for (k, d) in dC do
    if d.pos then all := all.push (k, d, "concl")
    else match dH[k]? with
      | some dh => all := all.push (k, dh, "hyp")
      | none => all := all.push (k, d, "pre")
  for (k, d) in dH do
    unless dC.contains k do all := all.push (k, d, "hyp")
  let mut deps := #[]
  for ((kind, key), d, wh) in all.qsort (fun a b => a.1.2 < b.1.2) do
    let pinned := kind != "dyn" && pins.pins kind key
    let impl := if kind == "dyn" then "dyn" else implOf env d.impl
    deps := deps.push (Json.mkObj [("kind", kind), ("key", key), ("where", wh),
      ("pinned", pinned),
      ("impl", impl), ("implName", d.impl.toString), ("via", d.prov)])
  let witness := match n with
    | .str p s => env.contains (.str p (s ++ "_witness"))
    | _ => false
  return Json.mkObj [("t", "ax"), ("name", n.toString), ("module", (modName env n).toString),
    ("deps", Json.arr deps), ("trunc", ← cx.trunc.get), ("npins", toJson pins.size),
    ("pinClasses", Json.arr ((inst.filterMap fun t => match t.getAppFn with
      | .const c _ => some (Json.str c.toString) | _ => none))),
    ("opaqueVals", Json.arr ((← cx.opaqueVals.get).toArray.map (Json.str ·.toString))),
    ("witness", witness), ("ms", toJson ((← IO.monoMsNow) - t0))]

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let mut cfg : Cfg := {}
  for a in args do
    if let some d := a.dropPrefix? "--fuel=" then cfg := { cfg with fuel := d.toString.toNat! }
  let axFile := args.findSome? fun a => (a.dropPrefix? "--axioms=").map (·.toString)
  let mods : Array Name := (args.filter (!·.startsWith "--")).toArray.map String.toName
  let some f := axFile | IO.eprintln "usage: etc/PinCheck.lean --axioms=FILE [--fuel=N] MODULE..."; return 2
  if mods.isEmpty then IO.eprintln "no modules"; return 2
  let out ← IO.getStdout
  let emit := fun (j : Json) => do out.putStrLn j.compress; out.flush
  let t0 ← IO.monoMsNow
  let env ← importModules (mods.map fun m => { module := m, importAll := true }) {} (loadExts := true)
  let t1 ← IO.monoMsNow
  emit (Json.mkObj [("t", "imported"), ("ms", t1 - t0), ("modules", mods.size)])
  let rmemo ← IO.mkRef {}
  let cmemo ← IO.mkRef {}
  let cx : Ctx := { env, rmemo, cache := ← IO.mkRef {}, fuel := ← IO.mkRef 0,
                    trunc := ← IO.mkRef false, opaqueVals := ← IO.mkRef {}, stats := ← IO.mkRef {} }
  let names := (← IO.FS.lines f).filter (· ≠ "") |>.map String.toName
  let mut n : Nat := 0
  for nm in names do
    cx.stats.set {}
    emit (← checkAxiom cx cfg.fuel cmemo nm)
    if args.contains "--stats" then
      let top := (← cx.stats.get).toArray.qsort (fun a b => a.2 > b.2)
      emit (Json.mkObj [("t", "stats"), ("name", nm.toString),
        ("top", Json.arr ((top.extract 0 30).map fun (c, k) => Json.str s!"{k} {c}"))])
    n := n + 1
  emit (Json.mkObj [("t", "done"), ("axioms", toJson n), ("ms", (← IO.monoMsNow) - t1)])
  return 0
