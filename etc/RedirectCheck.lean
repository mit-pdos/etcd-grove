/-
**The redirect guard**'s Lean side. Not part of the lakefile; run through `etc/redirect-check.py`, whose docstring says what it protects
and what it does not cover:

    lake env lean --run etc/RedirectCheck.lean --names=FILE MODULE...
    lake env lean --run etc/RedirectCheck.lean --names=FILE --test=etc/redirect-tests/RedirectTests.lean

It lists every constant that **mentions a sender** in its type, or in its value unless it is a theorem: a Go name of FILE (as a literal, or through a
constant defined as that literal, or as the constant of its body), or a sending method of `*http.Client`, as a method of that type or as the constant
of its body. For a method it says whether the statement has the check. One JSON object per line: `mention`, `done`.

**The check**: the expression has a `clientAt c rt tmo cr`, and every one it has comes with a `redirLastOk cr` of the same `cr`. A definition to which a
sender is passed is unfolded first (`ClientGet_implSpecP Client.Get.impl ..`), so that what counts is said of that sender, not elsewhere in the statement.
-/
import Lean
open Lean

def senders : List String := ["Do", "do", "Get", "Head", "Post", "PostForm"]
def nClientTy : Name := `Perennial.net.http.Client.ty
def nClientAt : Name := `Perennial.EtcdGrove.http.clientAt
def nLast : Name := `Perennial.EtcdGrove.http.redirLastOk

partial def natLit? : Expr → Option Nat
  | .lit (.natVal k) => some k
  | .mdata _ e => natLit? e
  | e => if e.isAppOfArity ``OfNat.ofNat 3 then natLit? (e.getArg! 1) else none

partial def bytesOf? (e : Expr) (acc : ByteArray := .empty) : Option ByteArray :=
  let e := e.consumeMData
  if e.isAppOfArity ``List.nil 1 then some acc
  else if e.isAppOfArity ``List.cons 3 then
    let hd := e.getArg! 1
    match if hd.isAppOfArity ``BitVec.ofNat 2 then natLit? (hd.getArg! 1) else none with
    | some b => bytesOf? (e.getArg! 2) (acc.push b.toUInt8)
    | none => none
  else none

/-- The sender that this node is, whatever is below it: a body, or an application with a method's name beside the type `*http.Client`. -/
def sender? (e : Expr) : Option String :=
  match e with
  | .const c _ => senders.findSome? fun m => if c == ((`Perennial.net.http.Client).str m).str "impl" then some s!"(*http.Client).{m}" else none
  | .app .. =>
    let as := e.getAppArgs
    if as.any (fun a => a.getUsedConstants.contains nClientTy && a.approxDepth < 32) then
      as.findSome? fun a => ((bytesOf? a).bind String.fromUTF8?).bind fun s =>
        if senders.contains s then some s!"(*http.Client).{s}" else none
    else none
  | _ => none

structure Found where
  names : NameSet := {}
  strs : Std.HashSet String := {}
  meths : Std.HashSet String := {}
  ty : Bool := false

/-- The constants, the literals and the sending methods of an expression, each subterm visited once. -/
unsafe def visit (e : Expr) (st : Std.HashSet USize × Found) : Std.HashSet USize × Found :=
  match e with
  | .bvar .. | .sort .. | .lit .. | .fvar .. | .mvar .. => st
  | .const c _ =>
    let f := { st.2 with names := st.2.names.insert c, ty := st.2.ty || c == nClientTy }
    (st.1, match sender? e with | some m => { f with meths := f.meths.insert m } | none => f)
  | _ =>
    let p := ptrAddrUnsafe e
    if st.1.contains p then st else
    let st := (st.1.insert p, st.2)
    match (if e.isAppOfArity ``List.cons 3 then bytesOf? e else none) with
    | some bs => match String.fromUTF8? bs with
      | some s => (st.1, { st.2 with strs := st.2.strs.insert s })
      | none => st
    | none => match e with
      | .app f a => visit a (visit f st)
      | .lam _ d b _ | .forallE _ d b _ => visit b (visit d st)
      | .letE _ t v b _ => visit b (visit v (visit t st))
      | .mdata _ e => visit e st
      | .proj _ _ e => visit e st
      | _ => st

/-- The sending methods of an expression (`sender?` of its nodes); costly, so only for one that names the type or a body. -/
def methsOf (e : Expr) : Std.HashSet String := Id.run do
  let mut r := {}
  let mut seen : Std.HashSet Expr := {}
  let mut todo := #[e]
  while !todo.isEmpty do
    let e := todo.back!
    todo := todo.pop
    if seen.contains e then continue
    seen := seen.insert e
    if let some m := sender? e then r := r.insert m
    match e with
    | .app f a => todo := (todo.push f).push a
    | .lam _ d b _ | .forallE _ d b _ => todo := (todo.push d).push b
    | .letE _ t v b _ => todo := ((todo.push t).push v).push b
    | .mdata _ e | .proj _ _ e => todo := todo.push e
    | _ => pure ()
  return r

/-- A definition of this repository's, not a translation's: what may stand between a sender and its statement. -/
def unfolds (env : Environment) (n : Name) : Option DefinitionVal := do
  let i ← env.getModuleIdxFor? n
  let m := env.header.moduleNames[i.toNat]!
  if [`Init, `Std, `Lean, `Batteries, `Qq, `Iris, `IrisMath, `Aesop, `Perennial].contains m.getRoot || m.components.contains `Code then none
  else match env.find? n with
    | some (.defnInfo d) => some d
    | _ => none

/-- `e` with each definition unfolded to which a sender is passed. -/
partial def expand (env : Environment) (local? : Name → Option DefinitionVal) (fuel : Nat) (e : Expr) : Expr :=
  if fuel == 0 then e else
  match e with
  | .app .. =>
    let f := e.getAppFn
    let as := e.getAppArgs
    let d? := match f with
      | .const n _ => if n == nClientAt || n == nLast then none else (unfolds env n).or (local? n)
      | _ => none
    match d? with
    | some d =>
      if as.any (fun a => !(methsOf a).isEmpty) then
        expand env local? (fuel - 1) ((d.value.instantiateLevelParams d.levelParams f.constLevels!).beta as)
      else mkAppN f (as.map (expand env local? fuel))
    | none => mkAppN (match f with | .const .. => f | _ => expand env local? fuel f) (as.map (expand env local? fuel))
  | .lam n d b i => .lam n (expand env local? fuel d) (expand env local? fuel b) i
  | .forallE n d b i => .forallE n (expand env local? fuel d) (expand env local? fuel b) i
  | .letE n t v b i => .letE n (expand env local? fuel t) (expand env local? fuel v) (expand env local? fuel b) i
  | .mdata _ e => expand env local? fuel e
  | .proj n i e => .proj n i (expand env local? fuel e)
  | e => e

/-- The `cr` of every `clientAt` and of every `redirLastOk`; each binder gets its own variable, so equal terms are the same `cr`. -/
partial def crs (e : Expr) : StateM (Nat × Array Expr × Array Expr) Unit := do
  let under (d b : Expr) : StateM (Nat × Array Expr × Array Expr) Unit := do
    crs d
    let k := (← get).1
    modify fun s => (k + 1, s.2)
    crs (b.instantiate1 (mkFVar ⟨.num `x k⟩))
  match e with
  | .app .. =>
    let as := e.getAppArgs
    if e.getAppFn.isConstOf nClientAt then modify fun s => (s.1, s.2.1.push as.back!, s.2.2)
    else if e.getAppFn.isConstOf nLast then modify fun s => (s.1, s.2.1, s.2.2.push as.back!)
    else
      crs e.getAppFn
      as.forM crs
  | .lam _ d b _ | .forallE _ d b _ => under d b
  | .letE _ t v b _ => crs t; crs (b.instantiate1 v)
  | .mdata _ e | .proj _ _ e => crs e
  | _ => pure ()

def checked (env : Environment) (local? : Name → Option DefinitionVal) (e : Expr) : Bool :=
  let (_, cs, ls) := ((crs (expand env local? 50 e)).run (0, #[], #[])).2
  !cs.isEmpty && cs.all ls.contains

/-- The declaration a constant belongs to: an inductive type's for what Lean makes with it. -/
def ownerOf (env : Environment) (n : Name) : Name :=
  let n := privateToUserName n
  let aux := ["mk", "rec", "recOn", "casesOn", "noConfusion", "noConfusionType", "below", "brecOn", "ctorIdx", "toCtorIdx", "ctorElim",
    "ctorElimType", "sizeOf_spec", "injEq", "inj", "ext", "ext_iff", "elim"]
  match n with
  | .str p s =>
    if env.getProjectionFnInfo? n |>.isSome then p
    else match env.find? p with
      | some (.inductInfo _) => if aux.contains s then p else n
      | _ => match p with
        | .str q s' => match env.find? q with
          | some (.inductInfo _) => if aux.contains s' then q else n
          | _ => n
        | _ => n
  | _ => n

/-- The literal a constant is the name for: `def Default : GoString := go!"log.Default"`. -/
partial def literal? : Expr → Option String
  | .lam _ _ b _ => literal? b
  | .mdata _ e => literal? e
  | e => (bytesOf? e).bind String.fromUTF8?

def resultType : Expr → Expr
  | .forallE _ _ b _ => resultType b
  | .mdata _ e => resultType e
  | e => e

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let test := args.findSome? fun a => (a.dropPrefix? "--test=").map (·.toString)
  let mods := (args.filter (!·.startsWith "--")).toArray.map String.toName
  let some nf := args.findSome? fun a => (a.dropPrefix? "--names=").map (·.toString)
    | throw (IO.userError "no --names=FILE")
  let go : Std.HashSet String := (← IO.FS.lines nf).foldl (fun s l => if l.isEmpty then s else s.insert l) {}
  enableInitializersExecution
  let env ← match test with
    | some tf => do
      let some env ← Lean.Elab.runFrontend (← IO.FS.readFile tf) {} (toString tf) `RedirectTests
        | throw (IO.userError s!"{tf}: elaboration failed")
      pure env
    | none =>
      if mods.isEmpty then throw (IO.userError "usage: etc/RedirectCheck.lean (MODULE... | --test=FILE)")
      importModules (mods.map fun m => { module := m, importAll := true }) {} (loadExts := true)
  let mn := env.header.moduleNames
  let stop := mn.map fun m => [`Init, `Std, `Lean, `Lake, `Batteries, `Qq, `Iris, `IrisMath, `Aesop].contains m.getRoot
  let imported := env.constants.map₁.fold (init := #[]) fun (cs : Array (Name × ConstantInfo)) n ci =>
    if (env.getModuleIdxFor? n).any fun i => stop[i.toNat]! then cs else cs.push (n, ci)
  let mine := env.constants.map₂.toList.toArray
  let cs := if test.isSome then mine else imported
  -- the definitions of the test file itself, which has no module
  let localDefs : NameMap DefinitionVal := if test.isNone then {} else mine.foldl (init := {}) fun m (n, ci) =>
    match ci with | .defnInfo d => m.insert n d | _ => m
  -- the constants that stand for a Go name, with the bodies beside them (`X.impl`, `X.init`)
  let mut watched : NameMap String := {}
  let mut bodies : NameMap String := {}
  for (n, ci) in (if test.isSome then imported ++ mine else imported) do
    if let .defnInfo d := ci then
      if (resultType d.type).isConstOf `Perennial.GoString then
        if let some s := literal? d.value then
          if go.contains s then
            watched := watched.insert n s
            for x in [n ++ `impl, n ++ `init] do
              if env.contains x then watched := watched.insert x s; bodies := bodies.insert x s
  let watch := watched
  -- (key, checked) of an expression; a Go name has no check
  let keysOf := fun (e : Expr) => Id.run do
    let f := (visit e ({}, {})).2
    let mut r : Array (String × Bool) := #[]
    for s in f.strs do if go.contains s then r := r.push (s, false)
    for c in f.names do if let some g := watch.find? c then unless r.contains (g, false) do r := r.push (g, false)
    if f.ty || !f.meths.isEmpty then
      let ms := methsOf e
      unless ms.isEmpty do
        let ok := checked env localDefs.find? e
        for m in ms do r := r.push (m, ok)
    return r
  let chunk := 2048
  let mut tasks : Array (Task (Array (Array (String × Bool) × Array (String × Bool)))) := #[]
  for i in [0:(cs.size + chunk - 1) / chunk] do
    let part := cs.extract (i * chunk) ((i + 1) * chunk)
    tasks := tasks.push (Task.spawn fun _ => part.map fun (_, ci) =>
      (keysOf ci.type, match ci with
        | .thmInfo _ => #[]
        | _ => match ci.value? (allowOpaque := true) with
          | some v => keysOf v
          | none => #[]))
  let out ← IO.getStdout
  let mut idx := 0
  let mut seen : Std.HashSet String := {}
  for t in tasks do
    for (kt, kv) in t.get do
      let (n, ci) := cs[idx]!
      idx := idx + 1
      let own := match sender? (.const n []) with | some m => if ci matches .opaqueInfo _ then none else some (m, false) | none => none
      let kb := ((bodies.find? n).map (·, false)).toArray ++ own.toArray
      if kt.isEmpty && kv.isEmpty && kb.isEmpty then continue
      let m := ((env.getModuleIdxFor? n).map (mn[·.toNat]!)).getD `_test
      let kind := match ci with
        | .axiomInfo _ => "axiom" | .thmInfo _ => "theorem" | .opaqueInfo _ => "opaque" | .defnInfo _ => "def" | _ => "inductive"
      -- the body of a translated function (or a term of one): a call in it is worth what is proved of the callee
      let isVal := [some `Perennial.val, some `Perennial.Expr].contains (resultType ci.type).getAppFn.constName?
      let name := (watched.find? n).isSome && (resultType ci.type).isConstOf `Perennial.GoString
      let body := kind == "def" && (isVal || (n matches .str _ "initialize'")) && m.components.contains `Code
      for (ks, w) in [(kt, "type"), (kv, "value"), (kb, "has a body")] do
        for (k, ok) in ks do
          let j := (Json.mkObj [("t", "mention"), ("key", k), ("checked", ok), ("decl", (ownerOf env n).toString), ("kind", kind), ("where", w),
            ("module", m.toString), ("body", body), ("name", name)]).compress
          unless seen.contains j do
            seen := seen.insert j
            out.putStrLn j
  let known := watched.toList.map (·.1) ++ [nClientTy, nClientAt, nLast, `Perennial.net.http.Client.Do.impl, `Perennial.net.http.Client.Get.impl]
  out.putStrLn (Json.mkObj [("t", "done"), ("constants", toJson cs.size),
    ("probes", Json.arr (if test.isSome then (cs.map (ownerOf env ·.1)).foldl (init := #[]) fun a n =>
      if n.getPrefix == `Perennial.Probe && ["caught_", "pass_", "limit_"].any (fun p => (n.componentsRev.head!.toString).startsWith p)
        && !a.contains (Json.str n.toString) then a.push (Json.str n.toString) else a else #[])),
    ("known", Json.arr ((known.filter env.contains).toArray.map (Json.str ·.toString)))]).compress
  return 0
