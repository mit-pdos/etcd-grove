/-
**The standard-logger guard**'s Lean side. Not part of the lakefile; run through `etc/stdlog-check.py`, whose docstring says what
it protects and what it does not cover:

    lake env lean --run etc/StdLogCheck.lean --names=FILE MODULE...
    lake env lean --run etc/StdLogCheck.lean --names=FILE --test=etc/stdlog-tests/StdLogTests.lean

It lists every constant of the environment that **mentions** something of the standard logger: in its type, or in its value unless it
is a theorem (a proof may use what it likes: its statement counts). One JSON object per line: `mention`, `done`.

What is looked for: the Go names of FILE, written as a literal (which elaborates to the list of the bytes), through a constant that is
defined as that literal (a translation's `log.Default`), or as the constant of its body (`log.Default.impl`, `log.std.init`); and the
predicates and fields below. It reads elaborated terms, so a notation, an open namespace or French quotes make no difference. Definitions are not unfolded: a definition that mentions one of these is itself listed.

A constant made by Lean for an inductive type (a constructor, a recursor, `noConfusion`, ...) is listed as the type.
-/
import Lean
open Lean

/-- A logger's memory, whichever logger: the predicate of an owned one, a term that takes the struct (a points-to of one, the
address of a field). -/
def consts : List (Name × String) := [
  (`Perennial.log.ownLogger, "ownLogger"),
  (`Perennial.log.ownLoggerDiscard, "ownLogger"),
  (`Perennial.log.Logger, "a log.Logger or a field of one"),
  (`Perennial.github_com.despreston.go_craq.StdLogger, "StdLogger"),
  (`Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.serveVars.body, "etcdhttp.serveVars's body"),
  (`Perennial.go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc.serverHandler.TagRPC.impl, "otelgrpc's serverHandler.TagRPC"),
  (`Perennial.go_opentelemetry_io.contrib.instrumentation.google_golang_org.grpc.otelgrpc.serverHandler.HandleRPC.impl, "otelgrpc's serverHandler.HandleRPC")]

def nLoggerTy : Name := `Perennial.log.Logger.ty
/-- The fields that hold the writer, of a `log.Logger`. -/
def fields : List String := ["out", "outMu"]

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

structure Found where
  names : NameSet := {}
  strs : Std.HashSet String := {}

/-- The constants and the literals of an expression, each subterm visited once. -/
unsafe def visit (e : Expr) (st : Std.HashSet USize × Found) : Std.HashSet USize × Found :=
  match e with
  | .bvar .. | .sort .. | .lit .. | .fvar .. | .mvar .. => st
  | .const c _ => (st.1, { st.2 with names := st.2.names.insert c })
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
      | .proj n _ e => visit e (st.1, { st.2 with names := st.2.names.insert n })
      | _ => st

/-- `watched`: the Go names, by the constants that stand for them. -/
def keysOf (go : Std.HashSet String) (watched : NameMap String) (f : Found) : Array String := Id.run do
  let mut r := #[]
  for s in f.strs do if go.contains s then r := r.push s
  for c in f.names do
    if let some g := watched.find? c then unless r.contains g do r := r.push g
  for (c, k) in consts do if f.names.contains c then r := r.push k
  if f.names.any (fun n => (`Perennial.log.Logger.SetOutput).isPrefixOf n) ||
      (f.names.any (fun n => (`Perennial.log.Logger).isPrefixOf n) && f.strs.contains "SetOutput") then r := r.push "(*log.Logger).SetOutput"
  if f.names.contains nLoggerTy || f.names.contains `Perennial.log.Logger then
    for s in fields do if f.strs.contains s then r := r.push ("log.Logger's " ++ s)
  return r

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
  let t0 ← IO.monoMsNow
  let test := args.findSome? fun a => (a.dropPrefix? "--test=").map (·.toString)
  let mods := (args.filter (!·.startsWith "--")).toArray.map String.toName
  let some nf := args.findSome? fun a => (a.dropPrefix? "--names=").map (·.toString)
    | throw (IO.userError "no --names=FILE")
  let go : Std.HashSet String := (← IO.FS.lines nf).foldl (fun s l => if l.isEmpty then s else s.insert l) {}
  enableInitializersExecution
  let env ← match test with
    | some tf => do
      let some env ← Lean.Elab.runFrontend (← IO.FS.readFile tf) {} (toString tf) `StdLogTests
        | throw (IO.userError s!"{tf}: elaboration failed")
      pure env
    | none =>
      if mods.isEmpty then throw (IO.userError "usage: etc/StdLogCheck.lean (MODULE... | --test=FILE)")
      importModules (mods.map fun m => { module := m, importAll := true }) {} (loadExts := true)
  let t1 ← IO.monoMsNow
  let mn := env.header.moduleNames
  let stop := mn.map fun m => [`Init, `Std, `Lean, `Lake, `Batteries, `Qq, `Iris, `IrisMath, `Aesop].contains m.getRoot
  let cs : Array (Name × ConstantInfo) :=
    if test.isSome then env.constants.map₂.toList.toArray
    else env.constants.map₁.fold (init := #[]) fun cs n ci =>
      if (env.getModuleIdxFor? n).any fun i => stop[i.toNat]! then cs else cs.push (n, ci)
  -- the constants that stand for a Go name, with the bodies beside them (`X.impl`, `X.init`)
  let mut watched : NameMap String := {}
  let mut bodies : NameMap String := {}
  let all := if test.isSome then env.constants.map₁.fold (init := cs) fun cs n ci =>
      if (env.getModuleIdxFor? n).any fun i => stop[i.toNat]! then cs else cs.push (n, ci) else cs
  for (n, ci) in all do
    if let .defnInfo d := ci then
      if (resultType d.type).isConstOf `Perennial.GoString then
        if let some s := literal? d.value then
          if go.contains s then
            watched := watched.insert n s
            for x in [n ++ `impl, n ++ `init] do
              if env.contains x then watched := watched.insert x s; bodies := bodies.insert x s
  let watch := watched
  let chunk := 2048
  let mut tasks : Array (Task (Array (Array String × Array String))) := #[]
  for i in [0:(cs.size + chunk - 1) / chunk] do
    let part := cs.extract (i * chunk) ((i + 1) * chunk)
    tasks := tasks.push (Task.spawn fun _ => part.map fun (_, ci) =>
      let ty := (visit ci.type ({}, {})).2
      let vl : Found := match ci with
        | .thmInfo _ => {}
        | _ => match ci.value? (allowOpaque := true) with
          | some v => (visit v ({}, {})).2
          | none => {}
      (keysOf go watch ty, keysOf go watch vl))
  let out ← IO.getStdout
  let mut idx := 0
  let mut seen : Std.HashSet String := {}
  for t in tasks do
    for (kt, kv) in t.get do
      let (n, ci) := cs[idx]!
      idx := idx + 1
      let kb := (bodies.find? n).toArray
      if kt.isEmpty && kv.isEmpty && kb.isEmpty then continue
      let m := ((env.getModuleIdxFor? n).map (mn[·.toNat]!)).getD `_test
      let kind := match ci with
        | .axiomInfo _ => "axiom" | .thmInfo _ => "theorem" | .opaqueInfo _ => "opaque" | .defnInfo _ => "def" | _ => "inductive"
      -- the body of a translated function (or a term of one): a call in it is worth what is proved of the callee
      let isVal := [some `Perennial.val, some `Perennial.Expr].contains (resultType ci.type).getAppFn.constName?
      let name := (watched.find? n).isSome && (resultType ci.type).isConstOf `Perennial.GoString
      let body := kind == "def" && (isVal || (n matches .str _ "initialize'")) && m.components.contains `Code
      for (ks, w) in [(kt, "type"), (kv, "value"), (kb, "has a body")] do
        for k in ks do
          let j := (Json.mkObj [("t", "mention"), ("key", k), ("decl", (ownerOf env n).toString), ("kind", kind), ("where", w),
            ("module", m.toString), ("body", body), ("name", name)]).compress
          unless seen.contains j do
            seen := seen.insert j
            out.putStrLn j
  let t2 ← IO.monoMsNow
  let known := watched.toList.map (·.1) ++ consts.map (·.1) ++ [nLoggerTy]
  out.putStrLn (Json.mkObj [("t", "done"), ("constants", toJson cs.size), ("ms", Json.arr #[toJson (t1 - t0), toJson (t2 - t1)]),
    ("probes", Json.arr (if test.isSome then (cs.map (ownerOf env ·.1)).foldl (init := #[]) fun a n =>
      if n.getPrefix == `Perennial.Probe && ["caught_", "pass_", "limit_"].any (fun p => (n.componentsRev.head!.toString).startsWith p)
        && !a.contains (Json.str n.toString) then a.push (Json.str n.toString) else a else #[])),
    ("known", Json.arr ((known.filter env.contains).toArray.map (Json.str ·.toString)))]).compress
  return 0
