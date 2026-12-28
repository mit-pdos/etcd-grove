/-
**The response-ReadFrom guard**'s Lean side. Not part of the lakefile; run through `etc/response-readfrom-check.py`, whose
docstring says what it protects and what it does not cover:

    lake env lean --run etc/ReadFromCheck.lean --names=FILE MODULE...
    lake env lean --run etc/ReadFromCheck.lean --test=etc/readfrom-tests/ReadFromTests.lean

It reads elaborated constants, so a spelling (an open namespace, French quotes, an alias) makes no difference. One JSON object per
line: `entry` (a finding of 1), `claim` (the findings of a declaration of 2), `done` (counts).

**1. Entries.** The type of every constant of the environment that mentions `FuncUnfold`/`MethodUnfold`, directly or through
definitions, is walked. An entry of a function or method of `entryFunc?`/`entryMeth?` is a finding wherever it stands (a class
field, an instance, a premise); an entry of a name or type the walk cannot tell is one unless it is a premise.

**2. Claims.** Walked are the types of every axiom, every `opaque`, every class's fields, and of every declaration named in FILE
(those that contain a `sorry`; for these also the type of each `sorry` in the body). In test mode: of every such declaration of
the test file. The walk looks for the function-table references `functions f`, `methods t m` and the instructions `FuncResolve f`,
`MethodResolve t m`, and for the constants that are the bodies of the functions looked for (`io.Copy.impl`).

* Definitions are unfolded and beta-reduced with their arguments, so a name or type passed through one is followed; projections of
  a literal record are reduced; a bound variable is a dummy constant, whose name or type is then unknown;
  one that a premise puts in a literal list (`∀ m, ⌜m ∈ [..]⌝ -∗ …`) is each element in turn. Both branches of an `if` are read.
* An inductive type or structure is walked through its constructors' fields, a theorem through its statement.
* An instance argument is not walked: every class is walked on its own, once, and its table entries are judged by 1. A class
  that stands as the conclusion, a hypothesis or a type argument is walked, its fields instantiated.
* Polarity: `→`, `-∗`, `⊢`, `¬` flip their left side. What stands in a premise is what the user of the statement must supply, and is
  reported apart (`"pol":"hyp"`). A position the walk cannot tell (an equation, an invariant, an argument of an opaque predicate or
  of an unknown function) counts as claimed.
* Not entered: `Countable`'s encodings of terms, and an extension's `ExtSemantics` (the machine's steps), as `etc/PinCheck.lean`.

The small readers of strings and types (`strOf?`, `renderType`) are `etc/PinCheck.lean`'s.
-/
import Lean
open Lean Meta

/-! ### What is looked for -/

def respMethods : List String := ["ReadFrom", "EnableFullDuplex", "SetReadDeadline", "SetDeadline", "Hijack"]
def httpCopies : List String :=
  ["ServeContent", "ServeFile", "ServeFileFS", "FileServer", "FileServerFS", "serveContent", "serveFile", "NewResponseController"]
def copyFuncs : List String := ["io.Copy", "io.CopyN", "io.CopyBuffer", "io.copyBuffer", "os.genericWriteTo"]

/-- A function no table entry may exist of. -/
def entryFunc? (f : String) : Bool := httpCopies.any fun g => f == "net/http." ++ g
def claimFunc? (f : String) : Bool := entryFunc? f || copyFuncs.contains f

/-- The type's Go name, without the pointer and the type arguments. -/
def baseTy (t : String) : String :=
  (((if t.startsWith "*" then (t.drop 1).toString else t).splitOn "[").head?).getD t

/-- A method no table entry may exist of; `m = "?"`: a method the walk cannot tell. -/
def entryMeth? (t m : String) : Bool :=
  let b := baseTy t
  let is (ms : List String) := m == "?" || ms.contains m
  (b == "net/http.response" && is respMethods) || b == "net/http.ResponseController" ||
    b == "net/http/httputil.ReverseProxy" || (b == "net/http.fileHandler" && is ["ServeHTTP"]) ||
    (b == "bufio.Writer" && is ["ReadFrom"]) || (b == "os.File" && is ["WriteTo"])

def claimMeth? (t m : String) : Bool :=
  let b := baseTy t
  let is (ms : List String) := m == "?" || ms.contains m
  entryMeth? t m || (b == "bufio.Reader" && is ["WriteTo"]) || (b == "bufio.ReadWriter" && is ["ReadFrom", "WriteTo"]) ||
    (b == "os.File" && is ["writeTo"]) || (b == "io.multiReader" && is ["WriteTo"]) || (b == "net.TCPConn" && is ["WriteTo"]) ||
    (b == "net/http.Response" && is ["Write"]) || (b == "net/http.Request" && is ["Write", "WriteProxy"])

/-- A method that is a claim about `*http.response` or a copy to it when its receiver is of any type. -/
def dynMeth? (m : String) : Bool := m == "?" || m == "WriteTo" || respMethods.contains m

/-! ### Readers of strings and types (`etc/PinCheck.lean`) -/

def nFunctions : Name := `Perennial.GoSemanticsFunctions.functions
def nMethods : Name := `Perennial.GoSemanticsFunctions.methods
def nFuncResolve : Name := `Perennial.GoInstruction.FuncResolve
def nMethodResolve : Name := `Perennial.GoInstruction.MethodResolve
def nFuncUnfold : Name := `Perennial.FuncUnfold
def nMethodUnfold : Name := `Perennial.MethodUnfold
def nExtSemantics : Name := `Perennial.ExtSemantics

def defValue? (env : Environment) (c : Name) (lvls : List Level) : Option Expr :=
  match env.find? c with
  | some (.defnInfo d) => some (d.value.instantiateLevelParams d.levelParams lvls)
  | _ => none

def unfoldHead? (env : Environment) (e : Expr) : Option Expr :=
  match e.getAppFn with
  | .const c lvls => (defValue? env c lvls).map fun v => v.beta e.getAppArgs
  | _ => none

partial def natLit? : Expr → Option Nat
  | .lit (.natVal k) => some k
  | .mdata _ e => natLit? e
  | e => if e.isAppOfArity ``OfNat.ofNat 3 then natLit? (e.getArg! 1) else none

partial def bytesOf? (e : Expr) : Option (List UInt8) :=
  if e.isAppOfArity ``List.nil 1 then some []
  else if e.isAppOfArity ``List.cons 3 then do
    let hd := e.getArg! 1
    let b ← if hd.isAppOfArity ``BitVec.ofNat 2 then natLit? (hd.getArg! 1) else none
    let tl ← bytesOf? (e.getArg! 2)
    some (b.toUInt8 :: tl)
  else none

partial def listElems? (e : Expr) : Option (List Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``List.nil 1 then some []
  else if e.isAppOfArity ``List.cons 3 then (listElems? (e.getArg! 2)).map (e.getArg! 1 :: ·)
  else none

/-- A bound variable, in the walk. -/
def dummy : Expr := mkConst `_readFromCheckVar

/-- `(mk a b c).2`, `R.f r` with `r` a definition of a literal record: the field. -/
partial def projReduce? (env : Environment) (e : Expr) (fuel : Nat := 24) : Option Expr :=
  if fuel = 0 then none else
  match e.getAppFn with
  | .proj _ i s => (field i s fuel).map fun v => v.beta e.getAppArgs
  | .const c _ =>
    match env.getProjectionFnInfo? c with
    | some pi =>
      let args := e.getAppArgs
      if h : pi.numParams < args.size then
        (field pi.i args[pi.numParams] fuel).map fun v => v.beta (args.extract (pi.numParams + 1) args.size)
      else none
    | none => none
  | _ => none
where
  field (i : Nat) (s : Expr) (fuel : Nat) : Option Expr :=
    let s := s.consumeMData.headBeta
    match s.getAppFn with
    | .const c _ =>
      match env.find? c with
      | some (.ctorInfo ci) => s.getAppArgs[ci.numParams + i]?
      | some (.defnInfo _) =>
        match (projReduce? env s (fuel - 1)).orElse fun _ => unfoldHead? env s with
        | some s' => if fuel = 0 then none else field i s' (fuel - 1)
        | none => none
      | _ => none
    | .proj .. => (projReduce? env s (fuel - 1)).bind fun s' => if fuel = 0 then none else field i s' (fuel - 1)
    | _ => none

/-- One step of the head: a projection of a record, else a definition. -/
def step? (env : Environment) (e : Expr) : Option Expr :=
  (projReduce? env e).orElse fun _ => unfoldHead? env e

partial def strOf? (env : Environment) (e : Expr) (fuel : Nat := 24) : Option String :=
  let e := e.consumeMData.headBeta
  match bytesOf? e with
  | some bs => String.fromUTF8? (ByteArray.mk bs.toArray)
  | none => if fuel = 0 then none else (step? env e).bind (strOf? env · (fuel - 1))

/-- The strings a term may denote: every branch of an `if` and of a `match` on a value the walk does not know; `none`: it
cannot tell. -/
partial def strsOf? (env : Environment) (e : Expr) (fuel : Nat := 24) : Option (List String) :=
  let e := e.consumeMData.headBeta
  match bytesOf? e with
  | some bs => (String.fromUTF8? (ByteArray.mk bs.toArray)).map ([·])
  | none =>
    if fuel = 0 then none else
    let as := e.getAppArgs
    let alts (xs : List Expr) : Option (List String) :=
      if xs.isEmpty then none else (xs.mapM (strsOf? env · (fuel - 1))).map (·.flatten.eraseDups)
    match e.getAppFn with
    | .const c _ =>
      if (c == ``ite || c == ``dite) && as.size == 5 then
        alts (if c == ``ite then [as[3]!, as[4]!] else [as[3]!.beta #[dummy], as[4]!.beta #[dummy]])
      else match (if c matches .str _ "casesOn" then env.find? c.getPrefix else none) with
        | some (.inductInfo i) =>
          -- `T.casesOn params motive indices major minors`
          let first := i.numParams + 1 + i.numIndices + 1
          if as.size == first + i.ctors.length then alts ((as.extract first as.size).toList.map body) else none
        | _ => (step? env e).bind (strsOf? env · (fuel - 1))
    | _ => (step? env e).bind (strsOf? env · (fuel - 1))
where
  body : Expr → Expr
    | .lam _ _ b _ => body (b.instantiate1 dummy)
    | e => e

/-- A type, by its Go name (`*pkg.T`, `pkg.T[args]`), or the constructor it is built by; `?`: the walk cannot tell. -/
partial def renderType (env : Environment) (e : Expr) (fuel : Nat := 24) : String :=
  let e := e.consumeMData.headBeta
  match e.getAppFn with
  | .const c _ =>
    if c == `Perennial.go.GoType.Named then
      let args := e.getAppArgs
      if args.size < 2 then "?" else
      match strOf? env args[args.size - 2]!, listElems? args[args.size - 1]! with
      | some s, some [] => s
      | some s, some ts => s ++ "[" ++ ", ".intercalate (ts.map (renderType env · fuel)) ++ "]"
      | some s, none => s ++ "[?]"
      | none, _ => "?"
    else if c == `Perennial.go.GoType.PointerType then "*" ++ renderType env e.appArg! fuel
    else match env.find? c with
      | some (.ctorInfo _) => c.componentsRev.head!.toString ++ "(..)"
      | some (.defnInfo _) => if fuel = 0 then "?" else ((step? env e).map (renderType env · (fuel - 1))).getD "?"
      | _ => "?"
  | .proj .. => if fuel = 0 then "?" else ((step? env e).map (renderType env · (fuel - 1))).getD "?"
  | _ => "?"

/-- The interface types of the environment, by Go name: `T.ty` with `T.underlying` an `InterfaceType`. -/
def isIfaceName (env : Environment) (e : Expr) : Bool := Id.run do
  let mut e := e.consumeMData.headBeta
  for _ in [0:24] do
    match e.getAppFn with
    | .const (.str p "ty") _ =>
      match env.find? (p ++ `underlying) with
      | some (.defnInfo d) =>
        let mut v := d.value
        while v.isLambda do v := v.bindingBody!
        return (renderType env v).startsWith "InterfaceType" || renderType env v == "?"
      | some _ => return true
      | none => pure ()
    | _ => pure ()
    match step? env e with
    | some e' => e := e'.headBeta
    | none => return true
  return true

/-! ### Relevance: what can reach a target -/

def isExtSemanticsInst (env : Environment) (c : Name) (ty : Expr) : Bool :=
  let rec strip : Expr → Expr
    | .forallE _ _ b _ => strip b
    | .mdata _ e => strip e
    | e => e
  (strip ty).isAppOf nExtSemantics &&
    match env.getModuleIdxFor? c with
    | some i => let cs := env.header.moduleNames[i.toNat]!.components
                (cs.zip cs.tail).any fun (a, b) => a == `GooseLang && b == `Ext
    | none => false

structure Ctx where
  env : Environment
  /-- walking for entries (`FuncUnfold`/`MethodUnfold`), else for claims -/
  entry : Bool
  /-- the module index is of Lean's, its library's or Iris's: nothing there names Perennial's constants -/
  stop : Array Bool
  /-- the module index is `Countable`'s encodings -/
  enc : Array Bool
  /-- the bodies of the functions looked for: the constant, its key -/
  bodies : Std.HashMap Name String
  crel : IO.Ref (Std.HashMap Name Bool)
  erel : IO.Ref (Std.HashMap Expr Bool)
  cache : IO.Ref (Std.HashMap (Expr × Int) (Array (Bool × String × Name)))
  fuel : IO.Ref Nat
  trunc : IO.Ref Bool
  /-- the negative answers of the relevance query under way, and whether it met a cycle (inductive types): then they hold
  only if the whole answer is negative -/
  neg : IO.Ref (Array (Name ⊕ Expr))
  cyc : IO.Ref Bool
  busy : IO.Ref (Std.HashSet Name)
  /-- whether a walk met itself: what was cached on the way is dropped once the declaration is walked -/
  wcyc : IO.Ref Bool
  wbusy : IO.Ref (Std.HashSet (Expr × Int))
  /-- heads whose arguments' polarity is not known, with a premise counted as claimed because of it -/
  unk : IO.Ref (Std.HashMap Name Nat)

def Ctx.target (cx : Ctx) (c : Name) : Bool :=
  if cx.entry then c == nFuncUnfold || c == nMethodUnfold
  else c == nFunctions || c == nMethods || c == nFuncResolve || c == nMethodResolve || cx.bodies.contains c

def Ctx.isStop (cx : Ctx) (c : Name) : Bool :=
  match cx.env.getModuleIdxFor? c with
  | some i => cx.stop[i.toNat]! || cx.enc[i.toNat]!
  | none => false

/-- The class a type is an application of, under binders. -/
partial def classHead? (env : Environment) : Expr → Option Name
  | .forallE _ _ b _ => classHead? env b
  | .mdata _ e => classHead? env e
  | e => match e.getAppFn with
    | .const c _ => if isClass env c then some c else none
    | _ => none

/-- The arguments of the class application under a type's binders (the class's fields are judged apart). -/
partial def classArgs : Expr → Array Expr
  | .forallE _ _ b _ => classArgs b
  | .mdata _ e => classArgs e
  | e => e.getAppArgs

mutual
/-- Whether an expression mentions a relevant constant, an instance binder's class aside. -/
partial def relE (cx : Ctx) (e : Expr) : IO Bool := do
  match e with
  | .const c _ => relC cx c
  | .bvar .. | .fvar .. | .mvar .. | .sort .. | .lit .. => return false
  | _ =>
    if let some b := (← cx.erel.get)[e]? then return b
    let r ← match e with
      | .app f a => do if ← relE cx f then pure true else relE cx a
      | .lam _ d b bi | .forallE _ d b bi => do if ← relB cx d bi then pure true else relE cx b
      | .letE _ t v b _ => do if ← relE cx t then pure true else if ← relE cx v then pure true else relE cx b
      | .mdata _ e | .proj _ _ e => relE cx e
      | _ => pure false
    cx.erel.modify (·.insert e r)
    unless r do cx.neg.modify (·.push (.inr e))
    return r

partial def relB (cx : Ctx) (d : Expr) (bi : BinderInfo) : IO Bool := do
  if bi.isInstImplicit && !cx.entry && (classHead? cx.env d).isSome then
    if (classHead? cx.env d).any fun c => c == nFuncUnfold || c == nMethodUnfold then return false
    (classArgs d).anyM (relE cx)
  else relE cx d

partial def relC (cx : Ctx) (c : Name) : IO Bool := do
  if cx.target c then return true
  if let some b := (← cx.crel.get)[c]? then return b
  if cx.isStop c then return false
  if (← cx.busy.get).contains c then cx.cyc.set true; return false
  cx.busy.modify (·.insert c)
  let r ← match cx.env.find? c with
    | some (.defnInfo d) => if isExtSemanticsInst cx.env c d.type then pure false else relE cx d.value
    | some (.thmInfo t) => if cx.entry then pure false else relE cx t.type
    | some (.inductInfo i) =>
      -- in a walk for entries every projection and constructor is a constant of its own
      if cx.entry || c == nFuncUnfold || c == nMethodUnfold then pure false
      else i.ctors.anyM fun k => match cx.env.find? k with
        | some ci => relE cx ci.type
        | none => pure false
    | _ => pure false
  cx.busy.modify (·.erase c)
  cx.crel.modify (·.insert c r)
  unless r do cx.neg.modify (·.push (.inl c))
  return r
end

/-- A whole relevance query. -/
def rel (cx : Ctx) (e : Expr) : IO Bool := do
  if let some b := (← cx.erel.get)[e]? then return b
  cx.neg.set #[]; cx.cyc.set false
  let r ← relE cx e
  if r && (← cx.cyc.get) then
    for x in ← cx.neg.get do
      match x with
      | .inl c => cx.crel.modify (·.erase c)
      | .inr e => cx.erel.modify (·.erase e)
  return r

/-! ### The walk -/

abbrev Finds := Array (Bool × String × Name)

def addF (a : Finds) (f : Bool × String × Name) : Finds := if a.contains f then a else a.push f
def union (a b : Finds) : Finds := b.foldl addF a

def flips : List Name := [`Iris.BI.BIBase.wand, `Iris.BI.BIBase.imp, `Iris.BI.BIBase.Entails]

/-- Heads every argument of which has the polarity of the whole. -/
def covariant : List Name :=
  [``And, ``Or, ``Exists, ``ite, ``dite, ``PLift, ``ULift, ``Nonempty, ``Subtype, ``Sigma, ``PSigma, ``Prod, ``Sum, ``PProd, ``List,
   ``Option, `Iris.BI.BIBase.sep, `Iris.BI.BIBase.and, `Iris.BI.BIBase.or, `Iris.BI.BIBase.forall, `Iris.BI.BIBase.exists,
   `Iris.BI.BIBase.pure, `Iris.BI.BIBase.persistently, `Iris.BI.BIBase.later, `Iris.BI.BIBase.laterN, `Iris.BI.BIBase.except0,
   `Iris.BI.BIBase.intuitionistically, `Iris.BI.BIBase.affinely, `Iris.BI.BIBase.absorbingly, `Iris.BI.BIBase.persistentlyIf,
   `Iris.BI.BIBase.intuitionisticallyIf, `Iris.BI.BIBase.affinelyIf, `Iris.BI.BIBase.absorbinglyIf, `Iris.BI.BIBase.EmpValid,
   `Iris.BI.BIBase.bigSep, `Iris.BUpd.bupd, `Iris.FUpd.fupd, `Iris.Wp.wp, `Iris.TotalWp.totalWp,
   `Iris.Algebra.bigOpL, `Iris.Algebra.bigOpM, `Iris.Algebra.bigOpS, `Iris.BI.bigSepL2]

/-- Heads not to be unfolded, of unknown polarity. -/
def bothWays : List Name := [``Eq, ``Iff, ``HEq, ``Ne]

/-- Whether `c` returns code, a GooseLang value or expression (`#v`): what stands in it has the polarity of the whole. -/
def isCode (ci : ConstantInfo) : Bool :=
  match ci.type.getForallBody.consumeMData.getAppFn with
  | .const c _ => c == `Perennial.val || c == `Perennial.Expr
  | _ => false

/-- Which arguments of `c` are instance arguments. -/
def instArgs (env : Environment) (c : Name) (n : Nat) : Array Bool := Id.run do
  let some ci := env.find? c | return Array.replicate n false
  let mut ty := ci.type
  let mut out := #[]
  for _ in [0:n] do
    match ty with
    | .forallE _ _ b bi => out := out.push bi.isInstImplicit; ty := b
    | _ => out := out.push false
  return out

/-- `∀ m, … ⌜m ∈ L ∧ …⌝ → …`, `L` a literal list: `L`'s elements, the values `m` ranges over (`b` the scope of `m`, the bound
variable `i`). Only a premise that guards the whole rest of the scope is looked at. -/
partial def ranges? (env : Environment) (b : Expr) (i : Nat) : Option (List Expr) :=
  match b with
  | .mdata _ b => ranges? env b i
  | .forallE _ d b' _ => (prem d i).orElse fun _ => ranges? env b' (i + 1)
  | _ =>
    let as := b.getAppArgs
    match b.getAppFn.constName? with
    | some c =>
      if c == `Iris.BI.BIBase.forall && as.size > 0 then
        match as.back! with
        | .lam _ _ b' _ => ranges? env b' (i + 1)
        | _ => none
      else if (c == `Iris.BI.BIBase.wand || c == `Iris.BI.BIBase.imp) && as.size ≥ 2 then
        (prem as[as.size - 2]! i).orElse fun _ => ranges? env as.back! i
      else none
    | none => none
where
  prem (p : Expr) (i : Nat) : Option (List Expr) :=
    let p := p.consumeMData
    let as := p.getAppArgs
    match p.getAppFn.constName? with
    | some c =>
      if c == `Iris.BI.BIBase.pure && as.size > 0 then prem as.back! i
      else if c == ``And || c == `Iris.BI.BIBase.sep || c == `Iris.BI.BIBase.and then
        if as.size ≥ 2 then (prem as[as.size - 2]! i).orElse fun _ => prem as.back! i else none
      else if c == ``Membership.mem && as.size == 5 && as[4]! == .bvar i then lit as[3]! 8 else none
    | none => none
  lit (l : Expr) (fuel : Nat) : Option (List Expr) :=
    if l.hasLooseBVars then none else
    match listElems? l with
    | some xs => some xs
    | none => if fuel = 0 then none else (step? env l).bind fun l' => lit l'.headBeta (fuel - 1)

partial def walk (cx : Ctx) (pol : Int) (e : Expr) : IO Finds := do
  if !(← rel cx e) then return #[]
  if let some r := (← cx.cache.get)[(e, pol)]? then return r
  -- a cycle adds nothing to the walk it is in
  if (← cx.wbusy.get).contains (e, pol) then cx.wcyc.set true; return #[]
  cx.wbusy.modify (·.insert (e, pol))
  let r ← go e
  cx.wbusy.modify (·.erase (e, pol))
  cx.cache.modify (·.insert (e, pol) r)
  return r
where
  site (key : String) : Finds := #[(pol ≥ 0, key, .anonymous)]
  func (f : Expr) : Finds := Id.run do
    let mut r := #[]
    for s in (strsOf? cx.env f).getD ["?"] do
      if s == "?" || (if cx.entry then entryFunc? s else claimFunc? s) then r := union r (site s!"func {s}")
    return r
  meth (t m : Expr) : Finds := ((strsOf? cx.env m).getD ["?"]).foldl (fun r ms => union r (meth1 t ms)) #[]
  meth1 (t : Expr) (ms : String) : Finds :=
    let ts := renderType cx.env t
    let any := baseTy ts == "?"
    if cx.entry then
      if any then (if dynMeth? ms then site s!"method {ts}.{ms}" else #[])
      else if entryMeth? ts ms then site s!"method {ts}.{ms}" else #[]
    else if claimMeth? ts ms then site s!"method {ts}.{ms}"
    else if dynMeth? ms then
      if any || ts.startsWith "InterfaceType" then site s!"method ?.{ms}"
      else if !ts.startsWith "*" && isIfaceName cx.env t then site s!"method {ts}.{ms}" else #[]
    else #[]
  args (p : Int) (c : Name) (as : Array Expr) : IO Finds := do
    let inst := instArgs cx.env c as.size
    let mut r := #[]
    for h : i in [0:as.size] do
      unless inst[i]! do r := union r (← walk cx p as[i])
    return r
  /-- a scope, its bound variable a dummy, or each element of the list a premise says it is in -/
  scope (b : Expr) : IO Finds := do
    match ranges? cx.env b 0 with
    | some xs => xs.foldlM (fun r x => return union r (← walk cx pol (b.instantiate1 x))) #[]
    | none => walk cx pol (b.instantiate1 dummy)
  /-- a definition's body, its own sites named by it -/
  unfold (c : Name) (e' : Expr) : IO Finds := do
    if (← cx.fuel.get) = 0 then cx.trunc.set true; return #[]
    cx.fuel.modify (· - 1)
    let fs ← walk cx pol e'.headBeta
    return fs.foldl (fun a (p, k, v) => addF a (p, k, if v.isAnonymous then c else v)) #[]
  /-- the fields of a constructor's type, its parameters given -/
  fields (ty : Expr) (params : Array Expr) (skip : Bool) : IO Finds := do
    let mut ty := ty
    for p in params do
      match ty with
      | .forallE _ _ b _ => ty := b.instantiate1 p
      | _ => pure ()
    let mut r := #[]
    while ty.isForall do
      match ty with
      | .forallE _ d b _ =>
        r := union r (← if skip then binder pol d else walk cx pol d)
        ty := b.instantiate1 dummy
      | _ => pure ()
    return r
  /-- an instance binder's type: a class's arguments only -/
  binder (p : Int) (d : Expr) : IO Finds := do
    if cx.entry then return ← walk cx p d
    match classHead? cx.env d with
    | some c =>
      if c == nFuncUnfold || c == nMethodUnfold then return #[]
      let mut d := d
      while d.isForall do d := d.bindingBody!.instantiate1 dummy
      args p c d.getAppArgs
    | none => walk cx p d
  go (e : Expr) : IO Finds := do
    match e with
    | .forallE _ d b bi =>
      let r ← if bi.isInstImplicit then binder (-pol) d else walk cx (-pol) d
      return union r (← scope b)
    | .lam _ d b bi =>
      let r ← if bi.isInstImplicit then binder pol d else walk cx pol d
      return union r (← scope b)
    | .letE _ _ v b _ => return union (← walk cx pol v) (← walk cx pol (b.instantiate1 v))
    | .mdata _ e => walk cx pol e
    | .proj _ _ s =>
      match projReduce? cx.env e with
      | some e' => walk cx pol e'
      | none => walk cx 0 s
    | .app .. | .const .. =>
      let as := e.getAppArgs
      let n := as.size
      match e.getAppFn with
      | .const c lvls =>
        if cx.entry then
          if c == nFuncUnfold && n ≥ 3 then return func as[n-3]!
          if c == nMethodUnfold && n ≥ 3 then return meth as[n-3]! as[n-2]!
        else
          if let some k := cx.bodies[c]? then return site s!"body {k}"
          if c == nFunctions && n ≥ 4 then return union (func as[2]!) (← args pol c as)
          if c == nMethods && n ≥ 4 then return union (meth as[2]! as[3]!) (← args pol c as)
          if c == nFuncResolve && n ≥ 2 then return func as[n-2]!
          if c == nMethodResolve && n ≥ 2 then return meth as[n-2]! as[n-1]!
          -- a reference that is not applied to its name
          if cx.target c then return site s!"unapplied {c}"
          if c == nFuncUnfold || c == nMethodUnfold then return #[]
        if flips.contains c && n ≥ 2 then
          return union (← walk cx (-pol) as[n-2]!) (← walk cx pol as[n-1]!)
        if c == ``Not && n == 1 then return ← walk cx (-pol) as[0]!
        if covariant.contains c || Meta.isMatcherCore cx.env c then
          -- a condition holds in one branch and fails in the other
          if (c == ``ite || c == ``dite) && n ≥ 2 then
            return union (← walk cx 0 as[1]!) (← args pol c as)
          return ← args pol c as
        if bothWays.contains c then return ← args 0 c as
        if let some e' := projReduce? cx.env e then return ← walk cx pol e'.headBeta
        match cx.env.find? c with
        | some (.defnInfo d) =>
          if isExtSemanticsInst cx.env c d.type then return #[]
          if cx.env.isProjectionFn c then
            -- of a record the walk cannot open: its fields are the type's
            if isCode (.defnInfo d) then return ← args pol c as
            return ← args 0 c as
          if cx.isStop c && !(d.type.getForallBody.isProp) then return ← unknown c as
          return ← unfold c (d.value.instantiateLevelParams d.levelParams lvls |>.beta as)
        | some (.inductInfo i) =>
          let mut r ← args 0 c as
          if !cx.entry && (← rel cx (mkConst c)) then
            for k in i.ctors do
              if let some ci := cx.env.find? k then
                let ps := (Array.range i.numParams).map fun j => as[j]?.getD dummy
                let fs ← fields (ci.type.instantiateLevelParams ci.levelParams lvls) ps (skip := false)
                r := union r (fs.map fun (p, k, v) => (p, k, if v.isAnonymous then c else v))
          return r
        | some (.thmInfo t) =>
          let mut r ← args 0 c as
          if !cx.entry && (← rel cx (mkConst c)) then
            let mut ty := t.type.instantiateLevelParams t.levelParams lvls
            for a in as do
              match ty with
              | .forallE _ _ b _ => ty := b.instantiate1 a
              | _ => pure ()
            let fs ← walk cx 0 ty
            r := union r (fs.map fun (p, k, v) => (p, k, if v.isAnonymous then c else v))
          return r
        | some (.ctorInfo _) | some (.recInfo _) => args pol c as
        | some ci => if isCode ci then args pol c as else unknown c as
        | none => unknown c as
      | f =>
        let mut r ← walk cx pol f
        for a in as do r := union r (← walk cx 0 a)
        return r
    | _ => return #[]
  unknown (c : Name) (as : Array Expr) : IO Finds := do
    let r ← args 0 c as
    unless r.isEmpty do cx.unk.modify fun m => m.insert c (m.getD c 0 + 1)
    return r

/-! ### The run -/

def modNameOf (env : Environment) (mn : Array Name) (c : Name) : Name :=
  match env.getModuleIdxFor? c with
  | some i => mn[i.toNat]!
  | none => `test

/-- The declaration a generated constant belongs to (a projection, constructor, recursor: its type). -/
def ownerOf (env : Environment) (c : Name) : Name :=
  match env.find? c with
  | some (.ctorInfo i) => i.induct
  | some (.recInfo i) => i.getMajorInduct
  | _ =>
    let isInd (n : Name) := (env.find? n).any (· matches .inductInfo _)
    let p := if c.isInternalDetail then c.getPrefix else c
    if (env.isProjectionFn c || c.isInternalDetail || isAuxRecursor env c || isNoConfusion env c ||
        ["injEq", "inj", "sizeOf_spec", "ext", "ext_iff"].any fun s => c.componentsRev.head? == some (Name.mkSimple s)) then Id.run do
      let mut p := p
      while !p.isAnonymous do
        if isInd p then return p
        p := p.getPrefix
      return c
    else c

/-- The types of the `sorry`s in an expression. -/
def sorryTypes (e : Expr) : Array Expr := Id.run do
  let mut out := #[]
  let mut todo := #[e]
  let mut seen : Std.HashSet Expr := {}
  while h : todo.size > 0 do
    let e := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains e then continue
    seen := seen.insert e
    if e.isAppOf ``sorryAx && e.getAppNumArgs ≥ 1 then
      let t := e.getAppArgs[0]!
      out := out.push (t.instantiate (Array.replicate t.looseBVarRange dummy))
    match e with
    | .app f a => todo := (todo.push f).push a
    | .lam _ d b _ | .forallE _ d b _ => todo := (todo.push d).push b
    | .letE _ t v b _ => todo := ((todo.push t).push v).push b
    | .mdata _ e | .proj _ _ e => todo := todo.push e
    | _ => pure ()
  return out

/-- The key of the function `c` is the body of, by its name (`io.Copy.impl`, `http.response.ReadFrom.impl`), if looked for. -/
def bodyKey? (env : Environment) (c : Name) : Option String :=
  match c with
  | .str p "impl" =>
    let f := match env.find? p with
      | some (.defnInfo d) =>
        let v := Id.run do
          let mut v := d.value
          while v.isLambda do v := v.bindingBody!
          return v
        (strOf? env v 2).filter claimFunc?
      | _ => none
    f.orElse fun _ => match p with
      | .str t m =>
        if env.contains (t ++ `ty) then
          let ts := renderType env (mkConst (t ++ `ty))
          if claimMeth? ts m then some s!"*{ts}.{m}" else none
        else none
      | _ => none
  | _ => none

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let opt (p : String) := args.findSome? fun a => (a.dropPrefix? p).map (·.toString)
  let mods : Array Name := (args.filter (!·.startsWith "--")).toArray.map String.toName
  let out ← IO.getStdout
  let emit := fun (j : Json) => do out.putStrLn j.compress; out.flush
  let t0 ← IO.monoMsNow
  let (env, test) ← match opt "--test=" with
    | some tf => do
      let some env ← Lean.Elab.runFrontend (← IO.FS.readFile tf) {} (toString tf) `ReadFromTests
        | throw (IO.userError s!"{tf}: elaboration failed")
      pure (env, true)
    | none => do
      if mods.isEmpty then throw (IO.userError "usage: etc/ReadFromCheck.lean (--names=FILE MODULE... | --test=FILE)")
      pure (← importModules (mods.map fun m => { module := m, importAll := true }) {} (loadExts := true), false)
  let t1 ← IO.monoMsNow
  let mn := env.header.moduleNames
  let stop := mn.map fun m => [`Init, `Std, `Lean, `Lake, `Batteries, `Qq, `Iris, `IrisMath, `Aesop].contains m.getRoot
  let enc := mn.map (· == `Perennial.GooseLang.Countable)
  -- the constants to look at: all but those of modules that cannot name Perennial's
  let mut cs : Array (Name × ConstantInfo) := #[]
  if test then
    for (n, ci) in env.constants.map₂.toList do cs := cs.push (n, ci)
  else
    cs := env.constants.map₁.fold (init := cs) fun cs n ci =>
      if (env.getModuleIdxFor? n).any fun i => stop[i.toNat]! then cs else cs.push (n, ci)
  -- the bodies of the functions looked for: by name in every module, and by the entries' implementations
  let mut bodies : Std.HashMap Name String := {}
  let allConsts := if test then env.header.moduleData.foldl (fun a md => a ++ md.constNames) (cs.map (·.1)) else cs.map (·.1)
  for n in allConsts do
    if let .str _ "impl" := n then
      if let some k := bodyKey? env n then bodies := bodies.insert n k
  let mk (entry : Bool) (bodies : Std.HashMap Name String) : IO Ctx := do
    return { env, entry, stop, enc, bodies, crel := ← IO.mkRef {}, erel := ← IO.mkRef {}, cache := ← IO.mkRef {},
             fuel := ← IO.mkRef 0, trunc := ← IO.mkRef false, neg := ← IO.mkRef #[], cyc := ← IO.mkRef false,
             busy := ← IO.mkRef {}, wcyc := ← IO.mkRef false, wbusy := ← IO.mkRef {}, unk := ← IO.mkRef {} }
  -- 1. entries. The types that name `FuncUnfold`/`MethodUnfold`, by a parallel scan for the constants used
  let ce ← mk true {}
  let chunk := 4096
  let mut tasks : Array (Task (Array (Array Name))) := #[]
  for i in [0:(cs.size + chunk - 1) / chunk] do
    let part := cs.extract (i * chunk) ((i + 1) * chunk)
    tasks := tasks.push (Task.spawn fun _ => part.map fun (_, ci) => ci.type.getUsedConstants)
  let mut nEntry := 0
  let mut idx := 0
  let mut seenE : Std.HashSet (String × Name) := {}
  for t in tasks do
    for us in t.get do
      let (n, ci) := cs[idx]!
      idx := idx + 1
      let mut hit := false
      for u in us do
        if ← rel ce (mkConst u) then hit := true; break
      unless hit do continue
      nEntry := nEntry + 1
      ce.fuel.set 100000; ce.trunc.set false
      let fs ← walk ce 1 ci.type
      let o := ownerOf env n
      if o == nFuncUnfold || o == nMethodUnfold then continue  -- the classes' own definition
      if ← ce.trunc.get then emit (Json.mkObj [("t", "trunc"), ("name", n.toString)])
      for (claimed, k, _) in fs do
        -- a premise about an entry the walk cannot tell: the lemma is generic
        if !claimed && (k.startsWith "func ?" || k.startsWith "method ?" || k.startsWith "method *?") then continue
        unless seenE.contains (k, o) do
          seenE := seenE.insert (k, o)
          emit (Json.mkObj [("t", "entry"), ("key", k), ("decl", o.toString), ("module", (modNameOf env mn n).toString)])
  let t2 ← IO.monoMsNow
  -- 2. claims
  let cc ← mk false bodies
  let named : Std.HashSet Name ← match opt "--names=" with
    | some f => do pure ((← IO.FS.lines f).foldl (fun s l => if l.isEmpty then s else s.insert l.toName) {})
    | none => pure {}
  let mut found : Std.HashSet Name := {}
  let mut axioms : Array String := #[]
  let mut counts : Std.HashMap String Nat := {}
  for (n, ci) in cs do
    let isNamed := named.contains n || named.contains (privateToUserName n)
    if isNamed then found := (found.insert n).insert (privateToUserName n)
    let sorries := if isNamed || test then
        sorryTypes ci.type ++ (match ci.value? (allowOpaque := true) with | some v => sorryTypes v | none => #[]) else #[]
    let kind? := match ci with
      | .axiomInfo _ => some "axiom"
      | .opaqueInfo _ => some "opaque"
      | .inductInfo _ => if isClass env n && n != nFuncUnfold && n != nMethodUnfold then some "class" else none
      | _ => none
    let kind? := if isNamed || !sorries.isEmpty then some "sorry" else kind?
    let some kind := kind? | continue
    if ci matches .axiomInfo _ then axioms := axioms.push (privateToUserName n).toString
    counts := counts.insert kind (counts.getD kind 0 + 1)
    cc.fuel.set 200000; cc.trunc.set false
    let fs ← match ci with
      | .inductInfo i =>
        let mut r := #[]
        for k in i.ctors do
          if let some c := env.find? k then
            r := union r (← walk.fields cc 1 c.type (Array.replicate i.numParams dummy) (skip := true))
        pure r
      | _ => walk cc 1 ci.type
    let mut fs := fs
    for s in sorries do fs := union fs (← walk cc 1 s)
    if ← cc.wcyc.get then cc.cache.set {}; cc.wcyc.set false
    if ← cc.trunc.get then emit (Json.mkObj [("t", "trunc"), ("name", n.toString)])
    unless fs.isEmpty do
      emit (Json.mkObj [("t", "claim"), ("kind", kind), ("name", (privateToUserName n).toString),
        ("module", (modNameOf env mn n).toString),
        ("finds", Json.arr (fs.map fun (p, k, v) =>
          Json.mkObj [("pol", if p then "claim" else "hyp"), ("key", k), ("via", if v.isAnonymous then "-" else v.toString)]))])
  let t3 ← IO.monoMsNow
  let miss := if test then #[] else (#[`Perennial.val, `Perennial.Expr].toList ++ flips ++ covariant ++ bothWays).toArray.filter (!env.contains ·)
  emit (Json.mkObj [("t", "done"), ("constants", toJson cs.size), ("entryTypes", toJson nEntry),
    ("counts", Json.mkObj (counts.toList.map fun (k, v) => (k, toJson v))),
    ("bodies", Json.arr ((bodies.toArray.map fun (n, k) => Json.str s!"{n} = {k}").qsort fun a b => a.compress < b.compress)),
    ("axioms", Json.arr (axioms.map Json.str)),
    ("probes", Json.arr (if test then (cs.map (ownerOf env ·.1)).foldl (init := #[]) fun a n =>
      let l := (n.componentsRev.head?.map (·.toString)).getD ""
      if n.getPrefix == `Perennial.Probe && ["caught_", "pass_", "limit_"].any (fun p => l.startsWith p) && !a.contains (Json.str n.toString)
      then a.push (Json.str n.toString) else a else #[])),
    ("named", Json.arr ((named.toArray.filter found.contains).map (Json.str ·.toString))),
    ("unk", Json.mkObj ((← cc.unk.get).toList.map fun (k, v) => (k.toString, toJson v))),
    ("absent", Json.arr (miss.map (Json.str ·.toString))),
    ("ms", Json.arr #[toJson (t1 - t0), toJson (t2 - t1), toJson (t3 - t2)])])
  return 0
