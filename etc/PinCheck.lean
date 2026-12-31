/-
**The pin gate** (etcd-grove#94). Not part of the lakefile; run with

    lake env lean --run etc/PinCheck.lean --axioms=FILE [--fuel=N] MODULE...
    lake env lean --run etc/PinCheck.lean --test=etc/pin-tests/PinCheckTests.lean

(`--trace`, for debugging and never judged: each interface-method occurrence the walk cannot fix to a
pinned entry printed with the definitions unfolded to reach it (at most `traceCap` per cached term and
finding; positive occurrences only), a `trace` line per axiom; an occurrence inside `callerSupplied`
(G-8) is printed as `cs`/`csT` with its key `.M via D` / `T.M via D`, and the occurrences of a scope G-7
split are printed per type (`dynT`/`csT`, the alternatives a type does not decide); `--no-tyeq`,
`--no-subst`, `--no-msguard`, `--no-uly-iface`, `--no-closure`, `--no-extstep`,
`--witness-any-opaque`, `--no-unit`, `--no-treetypes`, `--no-cs`: the walk without type facts, without
G-1's substitutions, without G-2's guards, with `MethodResolve` on a named interface type a table entry,
without the translate-closure rule, with extensions' `ExtSemantics` unfolded (G-5 off), with witnesses
free to replace any `opaque`, without G-6's unit rule, without G-7's `TreeTypes` split, without G-8's
caller-supplied tag, for comparison; `--test=FILE` elaborates FILE and checks its own axioms, the
gate's tests: `etc/pin-check.py --selftest`)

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
that the terms it unfolds are closed and their dependencies cached across the walk and across axioms;
but a binder whose type can hold an interface value is a fresh free variable of its own, which type
facts can be about (a term's free variables are renamed canonically for the cache).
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
only), and `direct` when the conclusion claims it directly rather than through a callback's or a
precondition's own hypothesis ("Direct claims" below); a type fact in force makes the receiver's
type a fixed one ("Type facts" below); `MethodResolve` on a named type a class of the axiom gives an
interface underlying type is one too ("Named interface types" below). An entry the conclusion claims
that a class pins to a translated body brings in the entries that body calls: those no class of the
axiom pins are `closure` dependencies ("The translate-closure rule" below). An extension's
`ExtSemantics` instance is not unfolded ("Extension step relations" below). A hypothesis `S (ok ii)` under
a fact `errors.TreeTypes S Ts` in force is split into one scope per type of `Ts` (G-7, "TreeTypes case
split" below). An interface method inside `callerSupplied P` is reported as `cs`, naming the definition
it passes through, instead of `dyn` (G-8, "Caller-supplied values" below). Past `--fuel` unfoldings of
uncached terms the walk stops and notes `trunc`.

Keys: a function is its Go name (the string its constant unfolds to; both branches of an `if`) and
its type arguments; a method is its receiver type (`*pkg.T`, a `Named` type's Go name) and its name.
`?` is a part the walk cannot name: a generic pin (`∀ T, FuncUnfold f [T] _`) pins every
instantiation of its name.

Each dependency is also classified by its body's constant (`X.impl`, `T.M.impl`): `translated` (a
definition outside `TrustedCode`), `trusted` (in `TrustedCode`), `trusted-opaque` (an `opaque`), or
`names-only` (none). And for an axiom with an interface-method claim or an `opaque` constant of
type `val` (a goose `X.init`, a trusted `X.impl`), its valid witness, if any ("Witnesses" below:
checked mechanically; it clears the axiom's `dyn`/`dyn-cb` findings), and the candidates rejected,
with why. A witness may read a sealed opaque `c` as its interpretation `c.interp`, accepted only as a
unit of the run (G-6, "Witnesses"): so the `ax` records are emitted once every axiom of the run is
walked (a `walked` line each before), followed by the `interpUnit`/`interpBad` records.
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

/-! ### Extension step relations (G-5)

An axiom stated over a concrete extension list (`netShaExts`, with its `GooseSemantics`
`netShaExtsSemantics`, SwiftPaxos's `encoding/gob` axioms) names that list's semantics, a tuple of
the extensions' `ExtSemantics` instances; unfolded, the reflection extension's step
(`ReflectOpStep`, Perennial `GooseLang/Ext/Reflect/Impl.lean`) resolves `FuncResolve f ts` for an
`f` it quantifies over, and the walk reported `unpinned … ?[?]`. That `FuncResolve` is not a claim
of the axiom about the function table: it is the extension's trusted semantics, a step the machine
takes on the table whatever the table is, exactly like `go.Semantics`'s own steps
(`method_interface_ok` resolves `methods i.ty m` for every `i`), which the walk never unfolds
either (they are fields of a class binder, `GooseSemantics.sems` of an abstract instance in every
other axiom). So an `ExtSemantics` instance is an atom: a constant whose type is
`ExtSemantics E` is not unfolded (`reaches` is false for it), exactly when it is declared in an
extension's module (a module path with `GooseLang.Ext` in it: Perennial's
`Perennial.GooseLang.Ext.<Name>.*`, this repository's `GooseLang.Ext.<Name>.*`), where an
extension's trusted semantics lives (CLAUDE.md, "Layout": part of the trust base, reviewed as
such). Only the instance stops: the extension list, the `GooseSemantics` tuple, `HasExt` and
everything else the statement names are walked as before, so a table entry the statement claims
beside the semantics (a `WP` of a call, a spec hypothesis) is still found, and an `ExtSemantics`
declared anywhere else (an axiom's own file) is unfolded as before: `unpin_g5_*`. `--no-extstep`
turns the rule off, for comparison. -/

def nExtSemantics : Name := `Perennial.ExtSemantics

/-- Whether `c` is an extension's `ExtSemantics` instance declared in an extension's module
("Extension step relations"). -/
def isExtSemanticsInst (env : Environment) (c : Name) : Bool :=
  match env.find? c with
  | some ci =>
    (stripForallsTy ci.type).isAppOf nExtSemantics &&
      (match env.getModuleIdxFor? c with
       | some i =>
         let cs := env.header.moduleNames[i.toNat]!.components
         (cs.zip cs.tail).any fun (a, b) => a == `GooseLang && b == `Ext
       | none => false)
  | none => false
where
  stripForallsTy : Expr → Expr
    | .forallE _ _ b _ => stripForallsTy b
    | .mdata _ e => stripForallsTy e
    | e => e

/-- Whether a definition's body reaches a target constant, transitively through definitions
(`extStep`: an extension's `ExtSemantics` instance is an atom, "Extension step relations"). -/
partial def reaches (env : Environment) (memo : IO.Ref (Std.HashMap Name Bool)) (c : Name)
    (extStep : Bool := true) : IO Bool := do
  if targets.contains c then return true
  if let some b := (← memo.get)[c]? then return b
  memo.modify (·.insert c false)  -- cycles: assume no
  -- `Countable`'s encodings of GooseLang terms: `GoInstruction.ofTree` builds a `FuncResolve` of
  -- decoded leaves (data, not a call)
  if (env.getModuleIdxFor? c).any (fun i => env.header.moduleNames[i.toNat]! == `Perennial.GooseLang.Countable) then
    return false
  if extStep && isExtSemanticsInst env c then return false
  let r ← match env.find? c with
    | some (.defnInfo d) => do
      let mut r := false
      for c' in d.value.getUsedConstants do
        if ← reaches env memo c' extStep then r := true; break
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
  /-- the head constant of the body (`X.impl`), for the translate-closure rule (`anonymous`: none) -/
  body : Name := .anonymous
deriving Inhabited

def modName (env : Environment) (c : Name) : Name :=
  match env.getModuleIdxFor? c with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

/-- The head constant of a pin's body (`X.impl` applied to its instance arguments, under lambdas). -/
def implHead (impl : Expr) : Name :=
  let rec strip : Expr → Expr
    | .lam _ _ b _ => strip b
    | .mdata _ e => strip e
    | e => e
  (strip impl).getAppFn.constName?.getD .anonymous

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

/-- An underlying-type fact a class contains ("Named interface types"): a named type whose underlying
type is an interface type (`iface key`), a generic named type whose every instantiation's is
(`gen name arity`), or a named type with the same underlying type as another (`edge key key'`). -/
inductive UlyFact where
  | iface (key : String)
  | gen (name : String) (arity : Nat)
  | edge (src dst : String)
deriving Inhabited

/-- A class type's own pins (its `FuncUnfold`/`MethodUnfold` fields, or itself if it is one)
and the classes of its other fields (the classes it contains: imported packages' `Assumptions`,
types' `TypeAssumptions`); memoized by the class's name. -/
abbrev ClassMemo := IO.Ref (Std.HashMap Name (Array Pin × Array Name × Array (String × Array String) × Array UlyFact))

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
        { kind := "func", key := funcKey env a b, impl := implKind env impl, via := c, body := implHead impl }
        else { kind := "method", key := methKey env a b, impl := implKind env impl, via := c, body := implHead impl })
    else none
  | _ => none

def classHead? (ty : Expr) : Option Name :=
  match (stripForalls ty).getAppFn with
  | .const c _ => some c
  | _ => none

/-- A `go.MethodSetIs t ms` fact (a goose `method_set`/`ptr_method_set` field): `t`'s key (as
`renderType`) and the method ids of `ms`, when `t` renders without `?` and every id of the list
literal is a string the walk can read (`none` otherwise: no fact). The set is exact: an id not in it
is not in `t`'s method set (`MethodSetIs.method_set_is`). -/
def methodSetFact? (env : Environment) (ty : Expr) : Option (String × Array String) :=
  let ty := stripForalls ty
  if !ty.isAppOf `Perennial.go.MethodSetIs || ty.getAppNumArgs < 2 then none else
  let args := ty.getAppArgs
  let t := args[args.size - 2]!; let ms := args[args.size - 1]!
  let key := renderType env t
  if key.contains '?' || key.startsWith "InterfaceType" then none else
  let rec elems (e : Expr) (fuel : Nat) : Option (List Expr) :=
    match listElems? e with
    | some xs => some xs
    | none => if fuel = 0 then none else (unfoldHead? env e.consumeMData).bind (elems · (fuel - 1))
  match elems ms 4 with
  | none => none
  | some xs =>
    let ids := xs.map fun x =>
      let x := x.consumeMData
      if x.isAppOfArity ``Prod.mk 4 then strOf? env (x.getArg! 2) else none
    if ids.any (·.isNone) then none else some (key, (ids.filterMap id).toArray)

/-- The type `e` unfolds to, if it is a named type `go.GoType.Named n ts` with `n` a string literal and
`ts` a list literal: `(n, ts)` (definitions unfolded as `renderType` does). -/
partial def namedArgs? (env : Environment) (e : Expr) (fuel : Nat := 12) : Option (String × List Expr) :=
  let e := e.consumeMData
  if e.isAppOf `Perennial.go.GoType.Named then
    let args := e.getAppArgs
    if args.size < 2 then none else do
    let n ← strOf? env args[args.size - 2]!
    let ts ← listElems? args[args.size - 1]!
    some (n, ts)
  else if fuel = 0 then none
  else (unfoldHead? env e).bind (namedArgs? env · (fuel - 1))

/-- The key `PinSet.ifaces` holds for a generic named type `n` with `k` type parameters whose every
instantiation has an interface underlying type (`UlyFact.gen`): `n[∀k]` (no rendered key has `∀`). -/
def genIfaceKey (n : String) (k : Nat) : String := n ++ "[∀" ++ toString k ++ "]"

/-- The `genIfaceKey` of a rendered key `n[T1, ..., Tk]` (`k ≥ 1`, no `?`): its name and the number
of its top-level type arguments. -/
def genKeyOf? (key : String) : Option String :=
  if key.contains '?' then none else
  let cs := key.toList
  let n := cs.takeWhile (· != '[')
  if n.length == cs.length || cs.getLast? != some ']' then none else
  let inner := (cs.drop (n.length + 1)).dropLast
  let (_, commas) := inner.foldl (fun (dc : Int × Nat) ch =>
    let (d, c) := dc
    if ch == '[' || ch == '(' then (d + 1, c) else if ch == ']' || ch == ')' then (d - 1, c)
    else if ch == ',' && d == 0 then (d, c + 1) else (d, c)) (0, 0)
  some (genIfaceKey (String.ofList n) (commas + 1))

/-- An underlying-type fact (a goose `underlying` field: `go.UnderlyingDirectedEq t u`, or
`go.UnderlyingEq t u` / `go.IsUnderlying t u`; all three are equations on `underlying`), as a
`UlyFact`. `MethodResolve t m` on a `t` whose underlying type is an interface type is a dynamic
dispatch (`go.InterfaceSemantics.method_interface_ok`, "Named interface types"):
- `iface`: `u` an interface type, `t`'s key (as `renderType`) without `?`;
- `gen`: `∀ (x₁ … xₖ : go.GoType), t' x₁ … xₖ ≤ u` with `t'` unfolding to `go.GoType.Named n [xᵢ…]`, its
  arguments distinct variables of the `∀` (so every instantiation `n[T₁, …, Tₖ]` is one of the fact's
  instances), and `u` an interface type (`grpc.BidiStreamingClient[Req, Res]`);
- `edge`: no binder, `go.UnderlyingDirectedEq t u` or `go.UnderlyingEq t u` (`underlying t =
  underlying u`; not `IsUnderlying`, which says `underlying t = u`) with `t` and `u` keys without `?`
  and `u` not an interface type (`type DepthLoggerV2 internal.DepthLoggerV2`): `t` is a named interface
  type if `u` is (`PinSet.ifaces`, resolved in `pinSet`). -/
def ulyIfaceFact? (env : Environment) (ty0 : Expr) : Option UlyFact :=
  let rec binders (e : Expr) (acc : Array Expr) : Array Expr × Expr :=
    match e with
    | .forallE _ d b _ => binders b (acc.push d)
    | .mdata _ e => binders e acc
    | e => (acc, e)
  let (bs, ty) := binders ty0 #[]
  let directed := ty.isAppOf `Perennial.go.UnderlyingDirectedEq
  let eq := directed || ty.isAppOf `Perennial.go.UnderlyingEq
  let ok := eq || ty.isAppOf `Perennial.go.IsUnderlying
  if !ok || ty.getAppNumArgs < 2 then none else
  let args := ty.getAppArgs
  let l := args[args.size - 2]!; let r := args[args.size - 1]!
  let key := renderType env l
  let rkey := renderType env r
  let rIface := rkey.startsWith "InterfaceType"
  if key.startsWith "InterfaceType" then none
  else if !key.contains '?' then
    if rIface then some (.iface key)
    else if eq && bs.isEmpty && !rkey.contains '?' then some (.edge key rkey)
    else none
  else if !rIface || bs.isEmpty || !bs.all (·.consumeMData.isConstOf `Perennial.go.GoType) then none
  else match namedArgs? env l with
    | some (n, xs@(_ :: _)) =>
      let ids := xs.filterMap fun x => match x.consumeMData with
        | .bvar i => if i < bs.size then some i else none
        | _ => none
      if ids.length == xs.length && ids.eraseDups.length == ids.length then some (.gen n xs.length)
      else none
    | _ => none

def classDirect (env : Environment) (memo : ClassMemo) (c : Name) :
    IO (Array Pin × Array Name × Array (String × Array String) × Array UlyFact) := do
  if let some r := (← memo.get)[c]? then return r
  let mut pins := #[]; let mut subs := #[]; let mut msets := #[]; let mut ifaces := #[]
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
              match methodSetFact? env d with
              | some f => msets := msets.push f
              | none =>
                match ulyIfaceFact? env d with
                | some f => ifaces := ifaces.push f
                | none =>
                  if let some c' := classHead? d then
                    if isStructure env c' then subs := subs.push c'
          i := i + 1
          t := b
        | _ => break
  memo.modify (·.insert c (pins, subs, msets, ifaces))
  return (pins, subs, msets, ifaces)

/-- The pins of the given instance types: every pin of every class they contain, transitively. -/
structure PinSet where
  exact : Std.HashSet String := {}   -- `kind key`
  wild : Std.HashSet String := {}    -- `kind base` of the pins with a `?` (generic fields)
  base : Std.HashSet String := {}    -- `kind base` of every pin
  size : Nat := 0
  impl : Std.HashMap String String := {}      -- `kind key` → its body's kind
  wildImpl : Std.HashMap String String := {}  -- `kind base` of a generic pin → its body's kind
  /-- the exact method sets the classes fix (`go.MethodSetIs` facts): type key → method ids -/
  msets : Std.HashMap String (Array String) := {}
  /-- the named types whose underlying type the classes fix to an interface type (`ulyIfaceFact?`:
  directly, through `edge` facts, or a generic type's `genIfaceKey`) -/
  ifaces : Std.HashSet String := {}
  /-- `kind key` → the head constant of its body (the translate-closure rule) -/
  body : Std.HashMap String Name := {}
  wildBody : Std.HashMap String Name := {}

def baseOf (key : String) : String := (key.splitOn "[").head!

/-- The longest chain of `UlyFact.edge`s `resolveUly` follows. -/
def maxUlyChain : Nat := 16

/-- Whether `t` is a named type `PinSet.ifaces` gives an interface underlying type: its key, or, for
an instantiation `n[T₁, …, Tₖ]` of a generic type (its arguments as written, whether or not the walk
can render them), `n`'s `genIfaceKey`. -/
def isUlyIface (env : Environment) (ifs : Std.HashSet String) (t : Expr) : Bool :=
  ifs.contains (renderType env t) ||
    match namedArgs? env t with
    | some (n, xs@(_ :: _)) => ifs.contains (genIfaceKey n xs.length)
    | _ => false

/-- The `PinSet.ifaces` of the classes' underlying-type facts: the `iface` keys, the `gen` facts'
`genIfaceKey`s, and every `edge` source whose chain of `edge`s (at most `maxUlyChain`, never revisiting
a key) reaches one of those (a key of the first kind, or a rendered instantiation of a generic one,
`genKeyOf?`). Each step is an equation `underlying t = underlying u`, so the chain gives `underlying t`
= the interface type; a chain ending at a type no fact makes an interface adds nothing. -/
def resolveUly (fs : Array UlyFact) : Std.HashSet String := Id.run do
  let mut base : Std.HashSet String := {}
  let mut edges : Std.HashMap String (Array String) := {}
  for f in fs do
    match f with
    | .iface k => base := base.insert k
    | .gen n k => base := base.insert (genIfaceKey n k)
    | .edge a b => edges := edges.insert a ((edges.getD a #[]).push b)
  let isIface (b : Std.HashSet String) (k : String) : Bool :=
    b.contains k || ((genKeyOf? k).map b.contains).getD false
  let mut out := base
  for (src, _) in edges do
    if isIface base src then continue
    -- breadth-first along the edges, bounded and without revisiting a key
    let mut seen : Std.HashSet String := ({} : Std.HashSet String).insert src
    let mut front : Array String := #[src]
    let mut found := false
    for _ in [0:maxUlyChain] do
      if found || front.isEmpty then break
      let mut next := #[]
      for k in front do
        for d in edges.getD k #[] do
          if isIface base d then found := true
          else if !seen.contains d then
            seen := seen.insert d
            next := next.push d
      front := next
    if found then out := out.insert src
  return out

def pinSet (env : Environment) (memo : ClassMemo) (tys : Array Expr) : IO PinSet := do
  let mut ps : PinSet := {}
  let mut seen : Std.HashSet Name := {}
  let mut todo : Array Name := #[]
  let mut ulys : Array UlyFact := #[]
  for t in tys do
    match unfoldPin? env t with
    | some p =>
      ps := { ps with exact := ps.exact.insert (p.kind ++ " " ++ p.key),
                      base := ps.base.insert (p.kind ++ " " ++ baseOf p.key), size := ps.size + 1,
                      impl := ps.impl.insert (p.kind ++ " " ++ p.key) p.impl,
                      body := ps.body.insert (p.kind ++ " " ++ p.key) p.body }
    | none =>
      match methodSetFact? env t with
      | some (k, ids) => unless ps.msets.contains k do ps := { ps with msets := ps.msets.insert k ids }
      | none =>
        match ulyIfaceFact? env t with
        | some f => ulys := ulys.push f
        | none => if let some c := classHead? t then todo := todo.push c
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    let (pins, subs, msets, ifaces) ← classDirect env memo c
    for (k, ids) in msets do
      unless ps.msets.contains k do ps := { ps with msets := ps.msets.insert k ids }
    ulys := ulys ++ ifaces
    for p in pins do
      let b := p.kind ++ " " ++ baseOf p.key
      ps := { ps with exact := ps.exact.insert (p.kind ++ " " ++ p.key), base := ps.base.insert b,
                      wild := if p.key.contains '?' then ps.wild.insert b else ps.wild,
                      size := ps.size + 1, impl := ps.impl.insert (p.kind ++ " " ++ p.key) p.impl,
                      wildImpl := if p.key.contains '?' then ps.wildImpl.insert b p.impl else ps.wildImpl,
                      body := ps.body.insert (p.kind ++ " " ++ p.key) p.body,
                      wildBody := if p.key.contains '?' then ps.wildBody.insert b p.body else ps.wildBody }
    for c' in subs do
      unless seen.contains c' do todo := todo.push c'
  return { ps with ifaces := resolveUly ulys }

/-- Whether the set pins an entry: its key exactly, or its name by a generic pin (`?` type
arguments: a `∀ T, FuncUnfold f [T] (impl T)` field), or any pin of the name for an entry whose
type arguments the walk could not name. -/
def PinSet.pins (ps : PinSet) (kind key : String) : Bool :=
  let b := kind ++ " " ++ baseOf key
  ps.exact.contains (kind ++ " " ++ key) || ps.wild.contains b ||
    (key.contains '?' && ps.base.contains b)

/-- The kind of the body an entry is pinned to (`none`: unpinned; a key with `?` pinned only by its
name: `?`). -/
def PinSet.pinImpl (ps : PinSet) (kind key : String) : Option String :=
  match ps.impl[kind ++ " " ++ key]? with
  | some i => some i
  | none => match ps.wildImpl[kind ++ " " ++ baseOf key]? with
    | some i => some i
    | none => if ps.pins kind key then some "?" else none

/-- The head constant of the body an entry is pinned to (as `pinImpl`). -/
def PinSet.pinBody (ps : PinSet) (kind key : String) : Option Name :=
  match ps.body[kind ++ " " ++ key]? with
  | some b => some b
  | none => ps.wildBody[kind ++ " " ++ baseOf key]?

/-- A dependency found by a walk: the innermost constant whose body names it (its provenance),
the Lean constant of the function's body where one exists (`X.impl`, `T.M.impl`), whether it
occurs at positive polarity (a claim of the statement) rather than only negatively (assumed: a
hypothesis, a precondition), and whether some positive occurrence is **direct**: not inside a
precondition's own hypothesis (see `pushFlip`). -/
structure DepInfo where
  prov : String
  impl : Name
  pos : Bool
  direct : Bool := false
  /-- a method a type fact made a fixed entry (`dynT`): its name, for its `dyn` line if unpinned -/
  meth : String := ""
  /-- a `dyn` dependency of a `MethodResolve` on a named interface type: that type's key
  ("Named interface types"; `etc/pin-check.py --check --update` renames its baseline line) -/
  ulyTy : String := ""
deriving Inhabited

abbrev DepSet := Std.HashMap (String × String) DepInfo

def DepSet.add (s : DepSet) (k : String × String) (d : DepInfo) : DepSet :=
  match s[k]? with
  | some d0 =>
    let d1 := if d.pos && !d0.pos then { d0 with pos := true, prov := d.prov } else d0
    if d.direct && !d1.direct then s.insert k { d1 with direct := true, prov := d.prov }
    else if d1.pos != d0.pos then s.insert k d1 else s
  | none => s.insert k d

/-- Type facts in scope: `(x, T)` for `x.ty = T` (`x : GoInterfaceOk`, a term naming a bound
variable of the walk; `T` a type the walk can name). -/
abbrev Eqs := List (Expr × Expr)

/-- The cache's key: a closed term (its bound variables renamed canonically, `canon`), the polarity,
the flip stack, the type facts about the term's variables, the fingerprint of the method sets the
axiom's classes fix (`Ctx.msets`: the guards they decide, "Method-set guards"), and the caller-supplied
predicate the term is inside (`Ctx.csVia`, G-8). -/
abbrev CacheKey := Expr × Bool × List UInt8 × Eqs × UInt64 × String

structure Ctx where
  env : Environment
  rmemo : IO.Ref (Std.HashMap Name Bool)
  /-- The dependencies of a closed term the walk unfolded, at a polarity, shared across axioms. -/
  cache : IO.Ref (Std.HashMap CacheKey (DepSet × Bool))
  fuel : IO.Ref Nat
  trunc : IO.Ref Bool
  opaqueVals : IO.Ref (Std.HashSet Name)
  /-- unfoldings per constant (`--stats`) -/
  stats : IO.Ref (Std.HashMap Name Nat)
  /-- the next fresh variable -/
  fresh : IO.Ref Nat
  /-- `needsName` per type constant -/
  nmemo : IO.Ref (Std.HashMap Name Bool)
  /-- `--no-tyeq`: type facts not used (for comparison) -/
  tyeq : Bool := true
  /-- `--no-msguard`: method-set guards not decided (for comparison) -/
  guards : Bool := true
  /-- `--no-subst`: G-1's substitutions not made (for comparison) -/
  subst : Bool := true
  /-- the exact method sets the current axiom's classes fix (`PinSet.msets`), and their fingerprint -/
  msets : IO.Ref (Std.HashMap String (Array String))
  msetFp : IO.Ref UInt64
  /-- the named types the current axiom's classes give an interface underlying type (`PinSet.ifaces`) -/
  ifaces : IO.Ref (Std.HashSet String)
  /-- `--no-uly-iface`: `MethodResolve` on a named interface type is a table entry (for comparison) -/
  uly : Bool := true
  /-- `--no-closure`: the translate-closure rule off (for comparison) -/
  closure : Bool := true
  /-- `--no-extstep`: extensions' `ExtSemantics` instances unfolded (G-5 off, for comparison) -/
  extStep : Bool := true
  /-- `--witness-any-opaque`: a witness may replace any `opaque`, not only function bodies (for comparison) -/
  wval : Bool := true
  /-- the translate-closure rule's walks of translated bodies: (body, `ifaces` fingerprint) → the
  entries the body names (with their body constants) and whether the walk was truncated -/
  bcache : IO.Ref (Std.HashMap (Name × UInt64) (Array ((String × String) × Name) × Bool))
  /-- `--trace` (debugging, not judged by `etc/pin-check.py`): every interface-method occurrence the walk
  cannot fix to a pinned entry (`dyn`, `dynT`) is recorded with the definitions unfolded to reach it
  (a cached term's occurrences kept relative to it and prefixed where it is used), emitted as a `trace`
  line after the axiom's -/
  trace : Bool := false
  /-- the definitions unfolded since the current cached term's root, innermost first -/
  stack : IO.Ref (List String)
  /-- the occurrences found since the current cached term's root: (finding, path from that root) -/
  traces : IO.Ref (Array (String × List String))
  /-- the occurrences of a cached term, relative to it (at most `traceCap`) -/
  tcache : IO.Ref (Std.HashMap CacheKey (Array (String × List String)))
  /-- G-6: per non-`val` opaque `c`, its interpretation `c.interp` if it has a valid one (`ok`), why
  not (`error`), or `none` (no `c.interp` in the environment) -/
  interps : IO.Ref (Std.HashMap Name (Option (Except String Name)))
  /-- `--no-unit`: G-6's unit rule off (for comparison) -/
  unit : Bool := true
  /-- `--no-treetypes`: G-7's case split off (for comparison) -/
  tree : Bool := true
  /-- `--no-cs`: G-8's caller-supplied tag off, its occurrences `dyn`/`dyn-cb` again (for comparison) -/
  csTag : Bool := true
  /-- G-8: inside `callerSupplied P`, the innermost named definition enclosing that occurrence (`-`: the
  axiom's statement itself); empty outside -/
  csVia : IO.Ref String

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

/-- What a bound variable is instantiated with before the walk goes under its binder (and the
axiom's own binders), unless its type can hold an interface value (`needsName`): so that the terms
the walk unfolds are closed, and their dependencies cached across the walk and across axioms. It
names nothing, so a key part that depends on a bound variable is `?`. -/
def dummy : Expr := mkConst `_pinCheckVar

/-! ### Type facts (etcd-grove#94 `dyn`, change 1)

A method called through an interface value `x : GoInterfaceOk` is `methods x.ty m`: no fixed table
entry (`dyn`). When a fact `x.ty = T` is in force where it occurs, the occurrence is
`methods T m`, an ordinary key, pinned or not by the axiom's classes like any other. The facts in
force: `⌜x.ty = T⌝` or `⌜x = interface.mk T v⌝` (or `GoInterface.ok x = interface.mkOk T v`, the
equation either way round) among the `∗`/`∧` siblings of the occurrence (pure facts hold in the
whole conjunction), on the left of a `-∗`/`→` it is on the right of, an `if x.ty = T then A else B`
condition inside `A`, and the axiom's own hypotheses in its conclusion. A disjunction
`x.ty = T₁ ∨ x.ty = T₂` (or a `∨` of conjunctions of facts, Lean's or Iris's) is a case split: the
scope is walked once per alternative (at most `maxAlts`), each with its own facts, as `branches`
does for `ite`. Each variable the walk can name a type fact about (a binder whose type holds a
`GoInterfaceOk`) is a fresh free variable of its own, so a fact is about that variable and no other;
`T` must render without `?` (no bound variable) and not be an interface type. The rewrite is an
equivalence (`⌜x.ty = T⌝ ∗ P x.ty ⊣⊢ ⌜x.ty = T⌝ ∗ P T`), so it neither adds nor hides a claim. The
facts are found through `∗`/`∧`, `∨`, `⌜⌝`, the persistence modalities, an `∃` (a fact whose type does
not name the bound variable) and up to `factFuel` definitions (a rep that fixes the type:
`isGauge g := ∃ l, ⌜g = ⟨ptr gauge.ty, #l⟩⌝ ∗ ...`). A method so fixed (`dynT`, key `T.m`) pinned by
the axiom's classes is no finding; unpinned, it stays the finding it was, `dyn .m` (listed with its
type as `dyn-typed`), so that the rewrite only ever clears findings. -/

def nGoIfaceOk : Name := `Perennial.GoInterfaceOk
def nGoIface : Name := `Perennial.GoInterface
def nIfaceTy : Name := `Perennial.GoInterfaceOk.ty
def nIfaceOkMk : Name := `Perennial.GoInterfaceOk.mk
def nIfaceMk : Name := `Perennial.interface.mk
def nIfaceMkOk : Name := `Perennial.interface.mkOk
def nIfaceOk : Name := `Perennial.GoInterface.ok

def nWand : Name := `Iris.BI.BIBase.wand
def nImp : Name := `Iris.BI.BIBase.imp
def nEntails : Name := `Iris.BI.BIBase.Entails
def nForall : Name := `Iris.BI.BIBase.forall
def nExists : Name := `Iris.BI.BIBase.exists
def nSep : Name := `Iris.BI.BIBase.sep
def nAnd : Name := `Iris.BI.BIBase.and
def nOr : Name := `Iris.BI.BIBase.or
def nPure : Name := `Iris.BI.BIBase.pure
def nPers : Name := `Iris.BI.BIBase.persistently
def nIntu : Name := `Iris.BI.intuitionistically
def nAff : Name := `Iris.BI.affinely
/-- Facts that hold both ways (an equation, an invariant's content): a claim under them is not a
direct claim (`pushFlip`'s mark 2). -/
def bothWays : List Name := [``Eq, ``Iff, ``HEq, `Iris.inv, `Iris.NonAtomicInvariant.inv]

/-- Whether a binder's type can hold an interface value (`GoInterfaceOk`, `GoInterface`, or a
structure with a field of such a type, recursively): such a binder is named by a fresh variable. -/
partial def needsNameP (env : Environment) (ty : Expr) (fuel : Nat := 4) : Bool :=
  match ty.consumeMData.getAppFn with
  | .const c _ =>
    if c == nGoIfaceOk || c == nGoIface then true
    else if fuel = 0 || !isStructure env c || isClass env c then false
    else match env.find? (getStructureCtor env c).name with
      | some (.ctorInfo ci) => go ci.type ci.numParams 0
      | _ => false
  | _ => false
where
  go (t : Expr) (np i : Nat) : Bool :=
    match t with
    | .forallE _ d b _ => (i ≥ np && needsNameP env d (fuel - 1)) || go b np (i + 1)
    | _ => false

/-- A predicate over interface values (`S : GoError → Prop`, `GoInterface → Prop`, `GoInterfaceOk →
Prop`): named by a fresh variable under G-7, so that a `TreeTypes S Ts` fact is about that `S` and no
other ("TreeTypes case split"). -/
def predNeedsName (env : Environment) (ty : Expr) : Bool :=
  match ty.consumeMData with
  | .forallE _ d b _ =>
    !b.hasLooseBVars && b.consumeMData.isProp &&
      (needsNameP env d || match unfoldHead? env d.consumeMData with
        | some d' => needsNameP env d'
        | none => false)
  | _ => false

def needsName (cx : Ctx) (ty : Expr) : IO Bool := do
  if cx.tyeq && cx.tree && predNeedsName cx.env ty then return true
  match ty.consumeMData.getAppFn with
  | .const c _ =>
    if let some b := (← cx.nmemo.get)[c]? then return b
    let b := needsNameP cx.env ty
    cx.nmemo.modify (·.insert c b)
    return b
  | _ => return false

def freshVar (cx : Ctx) : IO Expr := do
  let n ← cx.fresh.modifyGet fun n => (n, n + 1)
  return .fvar ⟨.num `_pinV n⟩

/-- `x` of `x.ty` (`GoInterfaceOk.ty x`, or its projection). -/
def ifaceOf? (e : Expr) : Option Expr :=
  let e := e.consumeMData
  if e.isAppOf nIfaceTy && e.getAppNumArgs ≥ 1 then some e.appArg!.consumeMData
  else match e with
    | .proj s 0 x => if s == nGoIfaceOk then some x.consumeMData else none
    | _ => none

/-- `T` of `interface.mk T v` / `⟨T, v⟩ : GoInterfaceOk`. -/
def mkTy? (e : Expr) : Option Expr :=
  let e := e.consumeMData
  if (e.isAppOf nIfaceMk || e.isAppOf nIfaceOkMk) && e.getAppNumArgs ≥ 2 then
    some (e.getArg! (e.getAppNumArgs - 2))
  else none

/-- `T` of `interface.mkOk T v` / `GoInterface.ok (interface.mk T v)`. -/
def mkOkTy? (e : Expr) : Option Expr :=
  let e := e.consumeMData
  if e.isAppOf nIfaceMkOk && e.getAppNumArgs ≥ 2 then some (e.getArg! (e.getAppNumArgs - 2))
  else if e.isAppOf nIfaceOk && e.getAppNumArgs ≥ 1 then mkTy? e.appArg!
  else none

/-- `x` of `GoInterface.ok x`. -/
def okArg? (e : Expr) : Option Expr :=
  let e := e.consumeMData
  if e.isAppOf nIfaceOk && e.getAppNumArgs ≥ 1 then some e.appArg!.consumeMData else none

/-- A term a type fact can be about: it names a fresh variable and no dummy. -/
def validX (x : Expr) : Bool :=
  x.hasFVar && !x.hasLooseBVars && (x.find? (·.isConstOf `_pinCheckVar)).isNone

def okTy (env : Environment) (t : Expr) : Bool :=
  !t.hasLooseBVars && !t.hasFVar &&
  let r := renderType env t
  !r.contains '?' && !r.startsWith "InterfaceType"

/-- A substitution fact (G-1): `(x, r)` for `x = r`, `x` a variable of the walk of type `GoInterface`
and `r` either `interface.mkOk T v` / `GoInterface.ok (interface.mk T v)` (a fixed type `T`) or
`GoInterface.ok y` (`y` a term a type fact may be about). Told apart from a type fact `(x, T)` by its
right side, never a `GoType`. -/
def isSubstFact (f : Expr × Expr) : Bool :=
  f.1.isFVar && (f.2.isAppOf nIfaceOk || f.2.isAppOf nIfaceMkOk)

/-- The type fact an equation `a = b` states, if any; or a substitution fact (`isSubstFact`). -/
def eqOf? (env : Environment) (a b : Expr) : Option (Expr × Expr) :=
  let one (a b : Expr) : Option (Expr × Expr) :=
    let a := a.consumeMData
    let ok (x t : Expr) := if validX x && okTy env t then some (x, t) else none
    match ifaceOf? a with
    | some x => ok x b
    | none => match mkTy? b with
      | some t => ok a t
      | none => match okArg? a, mkOkTy? b with
        | some x, some t => ok x t
        | _, _ =>
          -- G-1: `err = interface.mkOk T v` (`T` fixed), or `err = GoInterface.ok y`
          let b := b.consumeMData
          if a.isFVar && !b.hasLooseBVars then
            match mkOkTy? b with
            | some t => if okTy env t then some (a, b) else none
            | none => match okArg? b with
              | some y => if validX y then some (a, b) else none
              | none => none
          else none
  (one a b).orElse fun _ => one b a

def maxAlts : Nat := 32

/-! ### TreeTypes case split (G-7; coordinator-E, #94 7777268758, family 2)

An error tree is stated over a predicate `S` the producer chooses (`∃ S, errorIsTree S M t ∗ ⌜S e⌝`):
`errors.errorWalkTree`'s `□ ∀ ii, ⌜S (ok ii)⌝ -∗ errorWalkNode … ii` then claims `methods ii.ty "Is"` /
`"Unwrap"` of an `ii` whose type no fact fixes. A fact `Perennial.errors.TreeTypes S Ts` (`∀ ii, S (ok
ii) → ii.ty ∈ Ts`, matched by name: its last two arguments) with `Ts` a list literal of types (after at
most `factFuel` head unfoldings of a definition: the same list) makes the hypothesis `S (ok ii)` the
disjunction `ii.ty = T₁ ∨ … ∨ ii.ty = Tₙ`, and the scope of the hypothesis is walked once per `Tᵢ`
with the type fact `ii.ty = Tᵢ` (so that G-2/G-3's guards decide `Is`/`Unwrap` per type, and a typed
method is pinned or not per type). The `TreeTypes` fact must be in force on the path, exactly as a type
fact must be (G-3's condition: a conjunct beside the hypothesis' scope or an enclosing one, the left side
of an enclosing wand or implication, the axiom's own hypotheses; in a disjunction, only in the
alternative being walked; never from a sibling wand's left side): `flag_*_g7_disj`, `flag_*_g7_wandside`.
It may come before or after the hypothesis `S (ok ii)` on the path (a hypothesis met first is held as a
fact `(ii, _pinMem S)` until a `TreeTypes` fact about the same `S` joins it). `S` must be a variable of
the walk: a binder of a predicate over interface values is a fresh variable of its own under this rule
(`predNeedsName`), so a fact is about that `S` and no other (`flag_*_g7_otherS`). `Ts` not a literal list
(a variable, a term the walk cannot reduce to one) gives no fact (`flag_*_g7_nonlit`); an element that is
an interface type or does not render gives its alternative no type fact (the occurrence stays a `dyn`
there); `Ts = []` makes the hypothesis false, its scope unwalked. The split is an equivalence under the
fact (`TreeTypes S Ts ∗ (S (ok ii) → P) ⊣⊢ TreeTypes S Ts ∗ ∧ᵢ (ii.ty = Tᵢ → S (ok ii) → P)`), so it
neither adds nor hides a claim. `--no-treetypes` turns the rule off (and the predicate binders are the
dummy again), for comparison. -/

def nTreeTypes : Name := `Perennial.errors.TreeTypes
/-- The markers of G-7's facts in an `Eqs` (never a type: `isTyFact`): `(S, _pinTT Ts)` for `TreeTypes S
Ts`, `(ii, _pinMem S)` for a hypothesis `S (ok ii)`. -/
def mTT : Name := `_pinTT
def mMem : Name := `_pinMem

/-- Whether a fact of an `Eqs` is a type fact `(x, T)` (not one of G-7's markers). -/
def isTyFact (f : Expr × Expr) : Bool := !(f.2.isAppOf mTT || f.2.isAppOf mMem)

/-- The list literal a term denotes (up to `factFuel` head unfoldings). -/
partial def listLit? (env : Environment) (e : Expr) (fuel : Nat := 3) : Option (List Expr) :=
  match listElems? e with
  | some xs => some xs
  | none => if fuel = 0 then none else (unfoldHead? env e.consumeMData).bind (listLit? env · (fuel - 1))

/-- G-7's fact of a `Prop`: `TreeTypes S Ts` (`S` a variable of the walk, `Ts` a closed list literal),
or a hypothesis `S (ok ii)` (`ii` a term a type fact may be about). -/
def treeFact? (env : Environment) (p : Expr) : Option (Expr × Expr) :=
  let p := p.consumeMData
  if p.isAppOf nTreeTypes && p.getAppNumArgs ≥ 2 then
    let sV := (p.getArg! (p.getAppNumArgs - 2)).consumeMData
    let ts := p.getArg! (p.getAppNumArgs - 1)
    if sV.isFVar && !ts.hasFVar && !ts.hasLooseBVars then
      match listLit? env ts with
      | some xs => some (sV, mkApp (mkConst mTT) (xs.foldr (fun x l => mkApp2 (mkConst `_pinCons) x l) (mkConst `_pinNil)))
      | none => none
    else none
  else if p.getAppFn.isFVar && p.getAppNumArgs == 1 then
    match okArg? p.appArg! with
    | some ii => if validX ii then some (ii, mkApp (mkConst mMem) p.getAppFn) else none
    | none => none
  else none

/-- The types of a `_pinTT` marker. -/
partial def ttTypes (m : Expr) : List Expr :=
  let rec go (l : Expr) : List Expr :=
    if l.isAppOfArity `_pinCons 2 then l.getArg! 0 :: go (l.getArg! 1) else []
  go m.appArg!

/-- G-7: the alternatives of a scope's facts `alt` (under the facts `eqs` in force), each hypothesis
`S (ok ii)` (of `alt`, or held in `eqs`) of an `ii` no type fact fixes split by a `TreeTypes S Ts` fact in
force into one alternative per element of `Ts` (`ii.ty = T` added; no fact for an element that is not a
fixed type). -/
def treeSplit (env : Environment) (eqs alt : Eqs) : List Eqs := Id.run do
  let all := eqs ++ alt
  let tts := all.filter fun (_, m) => m.isAppOf mTT
  if tts.isEmpty then return [alt]
  let mut out : List Eqs := [alt]
  let mut done : List Expr := []
  for (x, m) in all do
    unless m.isAppOf mMem do continue
    if done.contains x || all.any (fun f => isTyFact f && f.1 == x) then continue
    let sV := m.appArg!
    let some (_, tm) := tts.find? (·.1 == sV) | continue
    done := x :: done
    let choices : List Eqs := (ttTypes tm).map fun t => if okTy env t then [(x, t)] else []
    out := (out.flatMap fun a => choices.map (a ++ ·)).eraseDups
    if out.length > maxAlts then return [[]]
  return out

/-- The alternatives of a conjunction of two scopes (`[[]]`, no fact, if more than `maxAlts`). -/
def prodAlts (a b : List Eqs) : List Eqs :=
  let r := (a.flatMap fun x => b.map (x ++ ·)).eraseDups
  if r.length > maxAlts then [[]] else r

def sumAlts (a b : List Eqs) : List Eqs :=
  let r := (a ++ b).eraseDups
  if r.length > maxAlts then [[]] else r

/-- The body of `∃ x, P x` (Lean's or Iris's) with `x` the dummy: a fact of `P` whose type does not
mention `x` holds of the whole (`okTy` refuses a type naming the dummy). -/
def existsBody? (e : Expr) : Option Expr :=
  let n := e.getAppNumArgs
  if (e.isAppOf ``Exists && n == 2) || (e.isAppOf nExists && n == 4) then
    match e.getArg! (n - 1) |>.consumeMData with
    | .lam _ _ b _ => some (b.instantiate1 dummy)
    | _ => none
  else none

/-- How many definitions `propAlts`/`eqAlts` unfold to find a fact (a rep that fixes the type,
`isGauge g := ∃ l, ⌜g = ⟨ptr gauge.ty, #l⟩⌝ ∗ ...`). -/
def factFuel : Nat := 3

mutual
/-- The type facts a `Prop` gives, as alternatives (`∨` splits). -/
partial def propAlts (env : Environment) (p : Expr) (fuel : Nat := factFuel) : List Eqs :=
  let p := p.consumeMData
  if let some f := treeFact? env p then [[f]] else
  if p.isAppOfArity ``And 2 then prodAlts (propAlts env (p.getArg! 0) fuel) (propAlts env (p.getArg! 1) fuel)
  else if p.isAppOfArity ``Or 2 then sumAlts (propAlts env (p.getArg! 0) fuel) (propAlts env (p.getArg! 1) fuel)
  else if p.isAppOfArity ``Eq 3 then
    match eqOf? env (p.getArg! 1) (p.getArg! 2) with
    | some q => [[q]]
    | none => [[]]
  else match existsBody? p with
    | some b => propAlts env b fuel
    | none => unfolded env p fuel

/-- The type facts an Iris proposition (or a `Prop`) gives, as alternatives: through `∗`/`∧`
(both), `∨` (each), `⌜⌝`, `□`/`<pers>`/`<affine>`, `∃` (a fact not about the bound variable) and
up to `factFuel` definitions. -/
partial def eqAlts (env : Environment) (e : Expr) (fuel : Nat := factFuel) : List Eqs :=
  let e := e.consumeMData
  match e.getAppFn with
  | .const c _ =>
    let n := e.getAppNumArgs
    if (c == nSep || c == nAnd) && n == 4 then prodAlts (eqAlts env (e.getArg! 2) fuel) (eqAlts env (e.getArg! 3) fuel)
    else if c == nOr && n == 4 then sumAlts (eqAlts env (e.getArg! 2) fuel) (eqAlts env (e.getArg! 3) fuel)
    else if c == nPure && n == 3 then propAlts env (e.getArg! 2) fuel
    else if (c == nPers || c == nIntu || c == nAff) && n == 3 then eqAlts env (e.getArg! 2) fuel
    else if c == nExists && n == 4 then
      match existsBody? e with
      | some b => eqAlts env b fuel
      | none => [[]]
    else propAlts env e fuel
  | _ => [[]]

/-- The facts of a definition's body (`fuel` unfoldings). -/
partial def unfolded (env : Environment) (e : Expr) (fuel : Nat) : List Eqs :=
  if fuel = 0 then [[]] else
  match e.getAppFn with
  | .const c _ =>
    if c == nWand || c == nImp || c == nEntails || c == nForall || targets.contains c then [[]] else
    match unfoldHead? env e with
    | some e' => eqAlts env e'.headBeta (fuel - 1)
    | none => [[]]
  | _ => [[]]
end

/-- The conjuncts of a `∗`/`∧` (Iris's or Lean's) tree. -/
partial def conjuncts (e : Expr) : List Expr :=
  let e' := e.consumeMData
  match e'.getAppFn with
  | .const c _ =>
    let n := e'.getAppNumArgs
    if (c == nSep || c == nAnd) && n == 4 then conjuncts (e'.getArg! 2) ++ conjuncts (e'.getArg! 3)
    else if c == ``And && n == 2 then conjuncts (e'.getArg! 0) ++ conjuncts (e'.getArg! 1)
    else [e]
  | _ => [e]

/-- A method's receiver type, with the type facts in force: `x.ty` is `T` for `x = interface.mk T v`
or a fact `x.ty = T`. -/
def normTy (eqs : Eqs) (t : Expr) : Expr :=
  match ifaceOf? t with
  | some x => match mkTy? x with
    | some ty => ty
    | none => match eqs.find? (fun f => isTyFact f && f.1 == x) with
      | some (_, ty) => ty
      | none => t
  | none => t

/-- A term with its free variables renamed in order of occurrence, and the type facts about them
(the others dropped): the cache key of a term, shared by the terms equal up to renaming. -/
def canon (e : Expr) (eqs : Eqs) : Expr × Eqs :=
  if !e.hasFVar then (e, []) else
  let st := collectFVars {} e
  let olds := st.fvarIds.map mkFVar
  let news := (Array.range st.fvarIds.size).map fun i => mkFVar ⟨.num `_pinC i⟩
  -- (a G-7 marker `_pinMem S` names a variable on its right side too)
  let rel := eqs.filter fun (x, t) => !x.hasAnyFVar (fun f => !st.fvarSet.contains f) &&
    !t.hasAnyFVar (fun f => !st.fvarSet.contains f)
  (e.replaceFVars olds news, rel.map fun (x, t) => (x.replaceFVars olds news, t.replaceFVars olds news))

/-! ### Named interface types (etcd-grove#94, coordinator-E 7757960341 item 4)

`MethodResolve t m` with `t` a named type whose underlying type is an interface type
(`reflectlite.Type`: `errors`' `reflectlite.TypeOf((*error)(nil)).Elem()`) is not the table entry
`methods t m`: `go.Semantics` fixes the step (`go.InterfaceSemantics.method_interface_ok`, for
`[t ≤u go.InterfaceType elems]`: on `interface.ok i` it is `methods i.ty m i.v`, the receiver's dynamic
type's method), exactly as for an interface type written out. So it is a `dyn` dependency, as that
one is. Only when a class the axiom takes fixes `t`'s underlying type to an interface type (a goose
`TypeAssumptions`' `underlying : go.UnderlyingDirectedEq t u`, or `go.UnderlyingEq`/`go.IsUnderlying`,
directly or contained, as pins are: `PinSet.ifaces`): without it an instance may give `t` another
underlying type, where the step is the table's. The `methods t m` an occurrence produces is
`methods i.ty m`, already a `dyn` dependency; a `methods t m` written with such a `t` stays the entry
it names. `--no-uly-iface` turns the rule off, for comparison.

Two more forms of the classes' facts give a named type an interface underlying type (pinC, helper
grpc's 11 rows): a **chain** of named types, each fact `t ≤ u` (`UnderlyingDirectedEq`/`UnderlyingEq`:
`underlying t = underlying u`) with `u` named, ending at an interface type (`type DepthLoggerV2
internal.DepthLoggerV2`, `models/grpc/grpclog/loggerv2.go:97`: goose's fact is `grpclog.DepthLoggerV2.ty <u
internal.DepthLoggerV2.ty`, the interface one step further), followed at most `maxUlyChain` steps
without revisiting a type; and a **generic** type, `∀ (x₁ … xₖ : go.GoType), n[x₁, …, xₖ] ≤ u` with
distinct `xᵢ` and `u` an interface type, which covers every instantiation `n[T₁, …, Tₖ]`
(`grpc.BidiStreamingClient[Req, Res]`). Every fact of a chain comes from a class the axiom takes, as
for one fact; a chain ending at a type no fact makes an interface, or at a non-interface type, leaves the
entry (`ulyIfaceFact?`, `resolveUly`, `isUlyIface`). -/

/-! ### Substituting an interface value's type (G-1; coordinator-E, #94 7753516603)

A type fact about an error or a stream `err : GoInterface` (`⌜err = interface.mkOk T v⌝`) does not
name the `GoInterfaceOk` a predicate binds inside (`errStrOk err := ∃ ei, ⌜err = GoInterface.ok ei⌝ ∗
… methods ei.ty …`, `statusErrOk err := □ ∀ e, ⌜err = ok e⌝ → …`, a `match err with | .ok ii => …`).
So where such a fact is in force (wherever a type fact would be, "Type facts"), `err` is replaced by
`interface.mkOk T v` in its scope: an equivalence (`⌜x = r⌝ ∗ P x ⊣⊢ ⌜x = r⌝ ∗ P r`), after which
the inner `interface.mkOk T v = GoInterface.ok ei` is the type fact `ei.ty = T` (and a `match` on it
reduces, `walk`'s matcher case). A fact `err = GoInterface.ok y` substitutes only when a type fact
`y.ty = T` is in force too, as `GoInterface.ok ⟨T, y.v⟩` (the same value: `y = ⟨y.ty, y.v⟩`); with
no type known it is dropped (nothing is learnt). Only a variable of the walk (`_pinA`/`_pinV`, a binder
whose type holds an interface value) is substituted, the first fact per variable. -/

/-- `GoInterface.ok ⟨T, y.v⟩`, with `r = GoInterface.ok y`'s instance argument. -/
def okOfTy (r t y : Expr) : Expr :=
  let inst := r.getAppArgs.extract 0 (r.getAppNumArgs - 1)
  mkAppN r.getAppFn (inst.push
    (mkAppN (mkConst nIfaceOkMk) (inst.push t |>.push (mkAppN (mkConst `Perennial.GoInterfaceOk.v) (inst.push y)))))

/-- The type facts of `alt` added to `eqs`, and its substitution facts applied to the scope `es`. -/
def extendScope (eqs alt : Eqs) (es : List Expr) : Eqs × List Expr :=
  let eqs' := eqs ++ alt.filter (!isSubstFact ·)
  let subs : List (Expr × Expr) := (alt.filter isSubstFact).foldl (fun acc (x, r) =>
    if acc.any (·.1 == x) then acc else
    if (mkOkTy? r).isSome then acc ++ [(x, r)] else
    match okArg? r with
    | some y => match eqs'.find? (fun f => isTyFact f && f.1 == y) with
      | some (_, t) => acc ++ [(x, okOfTy r.consumeMData t y)]
      | none => acc
    | none => acc) []
  if subs.isEmpty then (eqs', es) else
  (eqs', es.map fun e => subs.foldl (fun e (x, r) => e.replaceFVar x r) e)

/-! ### Method-set guards (G-2; coordinator-E, #94 7753516603)

A method an `Is`/`Unwrap` walk calls only if the receiver has it, `if methodSet ii.ty !! "Is" = some
sig then {{ … methods ii.ty "Is" … }} else ⌜…⌝` (`errors.errorWalkNode`), or under `⌜methodSet T !! m =
some sig⌝ → …`, is not claimed when `T`'s method set lacks `m`: the condition is false, so the `if` is
its `else` branch and the implication `True`. Decided only from a `go.MethodSetIs T ms` fact (exact:
an id not in `ms` is not in `T`'s method set) contained in a class the axiom takes (as pins are,
`PinSet.msets`; goose's `method_set`/`ptr_method_set` fields of `T.TypeAssumptions`), with `T` a fixed
type (written, or by a type fact in force), and only when `ms` has no entry for `m`; a present `m`
(with whatever signature), an unknown type or a type whose method set no class of the axiom fixes
leaves the guard undecided, and both branches walked. -/

/-- `(T's key, m)` of a condition `methodSet T !! m = some _` (either way round), `T` normalized by
the type facts in force. -/
def msGuard? (env : Environment) (eqs : Eqs) (cond : Expr) : Option (String × String) := do
  let c := cond.consumeMData
  guard (c.isAppOfArity ``Eq 3)
  let (l, r) := (c.getArg! 1 |>.consumeMData, c.getArg! 2 |>.consumeMData)
  let lk ← if r.isAppOf ``Option.some then some l else if l.isAppOf ``Option.some then some r else none
  -- `GMap.lookup (methodSet T) m`
  let (mp, m) ← if lk.isAppOf `Perennial.GMap.lookup && lk.getAppNumArgs ≥ 2 then
      some (lk.getArg! (lk.getAppNumArgs - 2), lk.getArg! (lk.getAppNumArgs - 1))
    else match lk with
      | .app (.proj `Perennial.GMap _ mp) m => some (mp, m)
      | _ => none
  let mp := mp.consumeMData
  let t ← if (mp.isAppOf `Perennial.methodSet || mp.isAppOf `Perennial.GoTypeFns.methodSet) && mp.getAppNumArgs ≥ 1 then
      some mp.appArg!
    else match mp with
      | .app (.proj `Perennial.GoTypeFns _ _) t => some t
      | _ => none
  let t := normTy eqs t
  guard (okTy env t)
  let ms ← strOf? env m
  return (renderType env t, ms)

/-- Whether a method-set guard is false: the type's exact method set (fixed by the axiom's classes)
lacks the method. -/
def guardFalse (msets : Std.HashMap String (Array String)) (env : Environment) (eqs : Eqs) (cond : Expr) : Bool :=
  match msGuard? env eqs cond with
  | some (k, m) => match msets[k]? with
    | some ids => !ids.contains m
    | none => false
  | none => false

/-- The guard of `⌜c⌝` (an Iris pure proposition, through `□`/`<pers>`/`<affine>`), or of a `Prop`. -/
partial def pureOf (e : Expr) : Expr :=
  let e := e.consumeMData
  match e.getAppFn with
  | .const c _ =>
    let n := e.getAppNumArgs
    if c == nPure && n == 3 then e.getArg! 2
    else if (c == nPers || c == nIntu || c == nAff) && n == 3 then pureOf (e.getArg! 2)
    else e
  | _ => e

/-- Whether a proposition is a continuation's application (`Φ v`, `Φ` a bound variable): the right
side of the wand whose left side is a triple's postcondition. -/
def isVarApp (e : Expr) : Bool :=
  match e.consumeMData.getAppFn with
  | .fvar _ => true
  | .const c _ => c == `_pinCheckVar
  | _ => false

/-! ### Guards contradicted by a later type fact (G-3; coordinator-E, #94 7757790827)

A method-set condition `methodSet T !! m = some _` taken as a hypothesis (the left side of a
`→`/`-∗`, an `if`'s condition in its `then` branch) or asserted as a fact (a conjunct of a `∗`/`∧`
scope, inside a `⌜…⌝`, Lean `∧`s split) is **held** in the scope it governs, and G-2's check
(`guardFalse`) is repeated wherever a scope's type facts grow (`walk`'s `under`): when a type fact in
force there fixes `T` to a type whose exact method set (a `go.MethodSetIs` fact of a class the axiom
takes) lacks `m`, that scope is contradictory and not walked. The type fact must be in force on the
path being walked: one of that scope's own type facts (a conjunct beside it, a wand's left side
enclosing it, the axiom's hypotheses), in the alternative of a disjunction the walk is in. A fact in one
disjunct does not discharge the other disjunct's path (`∨`: each alternative walked, the others
unaffected), and a fact on the left side of a sibling wand is not in force at all (`eqAlts` stops at a
wand), so neither prunes anything: `flag_*_g3_disj`, `flag_*_g3_wandside`. Held conditions do not
cross a definition's unfolding (it starts with none: fewer prunes, never more). `grpcErrMethodsOk`'s
`⌜methodSet e.ty !! "Is" = some _⌝ → … descIs (ok e) m -∗ … methods e.ty "Is"` (the `EtcdError`
disjunct of `descIs`: `EtcdError` has no `Is`) and `fmt.wrapErrIs`'s asserted `methodSet ii.ty !!
"Unwrap" = some _` beside a type fact `ii.ty = *errors.errorString` (which has no `Unwrap`) are the
cases. -/

/-- The method-set conditions `methodSet _ !! _ = some _` of a proposition (inside `⌜…⌝`, `□`, Lean
`∧`s split): those `walk` holds (G-3). -/
def guardsOf (e : Expr) : List Expr :=
  let rec go (p : Expr) (fuel : Nat) : List Expr :=
    match fuel with
    | 0 => []
    | fuel + 1 =>
      let p := p.consumeMData
      if p.isAppOfArity ``And 2 then go (p.getArg! 0) fuel ++ go (p.getArg! 1) fuel
      else if p.isAppOfArity ``Eq 3 &&
          ((p.getArg! 1).consumeMData.isAppOf ``Option.some || (p.getArg! 2).consumeMData.isAppOf ``Option.some) &&
          (p.find? fun x => x.isConstOf `Perennial.methodSet || x.isConstOf `Perennial.GoTypeFns.methodSet ||
            x.isConstOf `Perennial.GMap.lookup).isSome then [p]
      else []
  go (pureOf e) 16

/-! ### Direct claims and claims through a callback (etcd-grove#94 `dyn`, change 2)

The walk keeps, beside the polarity, the stack of the left sides it is in: `0` the left side of a
`-∗`/`→`/`⊢` (a precondition, an assumption), `1` the left side of a wand whose right side is a
continuation `Φ v` (a postcondition: `∀ Φ, P -∗ ▷ (∀ v, Q -∗ Φ v) -∗ WP e {{Φ}}`), `2` the arguments
of a fact that holds both ways (`bothWays`). A postcondition's left side cancels the enclosing one:
`Q` above is at `[0, 1]`, which is empty, as is a nested triple's postcondition inside a
postcondition (a produced closure's spec). A positive occurrence at the empty stack is **direct**
(`dyn`: the axiom claims the method's behaviour); a positive one under a non-empty stack is a claim
only through a flip pair (`dyn-cb`: inside a precondition, the argument spec of a callback the
caller supplies, a package fact's own hypothesis, or both ways). -/

def pushFlip (fl : List UInt8) (k : UInt8) : List UInt8 :=
  match k, fl with
  | 1, 0 :: rest => rest
  | _, _ => k :: fl

/-- The alternatives of a name: both branches of an `if` (`fileutil.lockFn ofd`). -/
partial def branches (e : Expr) : List Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``ite 5 then branches (e.getArg! 3) ++ branches (e.getArg! 4)
  else [e]

def runMeta (env : Environment) (x : MetaM α) (hb : Nat := 0) : IO α := do
  let opts : Options := ({} : Options) |>.insert `maxRecDepth (.ofNat 100000)
  let ctx : Core.Context := { fileName := "<pin-check>", fileMap := default, options := opts,
                              maxHeartbeats := hb }
  let (a, _) ← (x.run' {} {}).toIO ctx { env }
  return a

/-! ### Caller-supplied values (G-8; coordinator-E, #94 7777268758, families 3 and 4b)

A library function passing on a value its caller supplied (a context's `Value`, a handler's error)
states, about that value, the WP of a method of the value's own type: a claim the axiom makes only
because the caller made it. `Perennial.callerSupplied P` (`:= P`, matched by name: its last argument)
marks such a `P`. An interface-method occurrence the walk reaches inside it is reported with the kind
`cs` instead of `dyn`/`dyn-cb`, its key `.M via D`, where `D` is the innermost named definition
enclosing the `callerSupplied` occurrence (the walk's provenance there; `-` when the statement itself
writes it), so that each `cs` row names the caller-supplied predicate it passes through and the tag
cannot hide a producer-side claim: a method outside the marker stays `dyn` (`flag_*_g8_outside`). Only
the kind changes: a type fact in force still fixes the method, pinned (no finding) or not (`cs`, listed
with its type as `cs-typed`), and G-1..G-3, G-7 and witnesses apply as to `dyn`. Nested markers: the
innermost names `D`. `cs` rows are judged as `dyn` rows (`etc/pin-check.py`: the baseline only
shrinks), listed apart. `--no-cs` turns the tag off (`dyn`/`dyn-cb` again), for comparison. -/

def nCallerSupplied : Name := `Perennial.callerSupplied
/-- The separator of a `cs` key's method and predicate. -/
def csSep : String := " via "

/-- A `cs`/`csT` key's method part and predicate. -/
def splitCs (key : String) : String × String :=
  match key.splitOn csSep with
  | [k, v] => (k, v)
  | k :: rest => (k, csSep.intercalate rest)
  | [] => (key, "")

/-- `--trace`: the paths kept per cached term and finding. -/
def traceCap : Nat := 12

abbrev SeenKey := Expr × Bool × UInt64

partial def walk (cx : Ctx) (acc : IO.Ref DepSet) (seen : IO.Ref (Std.HashSet SeenKey))
    (prov : String) (pos : Bool) (fl : List UInt8) (eqs : Eqs) (gs : List Expr) (e : Expr) : IO Unit := do
  let csVia ← cx.csVia.get
  let sk : SeenKey := (e, pos, mixHash (mixHash (mixHash (hash fl) (hash eqs)) (hash gs)) (hash csVia))
  if (← seen.get).contains sk then return
  seen.modify (·.insert sk)
  let env := cx.env
  let add (kind0 key0 : String) (impl : Name) (meth : String := "") (ulyTy : String := "") : IO Unit := do
    -- G-8: inside `callerSupplied`, an interface method is `cs` (a typed one `csT`), its key naming the
    -- caller-supplied predicate
    let (kind, key) :=
      if csVia.isEmpty then (kind0, key0)
      else if kind0 == "dyn" then ("cs", key0 ++ csSep ++ csVia)
      else if kind0 == "dynT" then ("csT", key0 ++ csSep ++ csVia)
      else (kind0, key0)
    if cx.trace && pos && (kind == "dyn" || kind == "dynT" || kind == "cs" || kind == "csT") then
      let st ← cx.stack.get
      cx.traces.modify (·.push (s!"{kind} {key} pos={pos} direct={pos && fl.isEmpty}", st.reverse))
    acc.modify (·.add (kind, key) { prov, impl, pos, direct := pos && fl.isEmpty, meth, ulyTy })
  -- a method call: through an interface (`dyn`), on a type a type fact fixed (`dynT`), or on a
  -- named type; `MethodResolve` on a named type whose underlying type the axiom's classes fix to an
  -- interface type is a call through an interface too ("Named interface types")
  let meth (t0 m : Expr) (resolve : Bool) : IO Unit := do
    let t := if cx.tyeq then normTy eqs t0 else t0
    let ms := (strOf? env m).getD "?"
    if isInterfaceType env t then add "dyn" ("." ++ ms) .anonymous
    else if resolve && cx.uly && isUlyIface env (← cx.ifaces.get) t then
      add "dyn" ("." ++ ms) .anonymous (ulyTy := renderType env t)
    else if cx.tyeq && t != t0 && isInterfaceType env t0 then
      add "dynT" (methKey env t m) (methImplName env t m) ms
    else add "method" (methKey env t m) (methImplName env t m)
  let walkAt := walk cx acc seen prov
  let go := walkAt pos fl eqs gs
  let alts (l : Expr) : List Eqs := if cx.tyeq then eqAlts env l else [[]]
  let inst (d b : Expr) : IO Expr := do
    if cx.tyeq && (← needsName cx d) then return b.instantiate1 (← freshVar cx)
    return b.instantiate1 dummy
  -- a scope under the facts of `alt` (type facts added, substitutions applied: G-1), holding the
  -- method-set conditions `gs'`: not walked if one is false under its type facts (G-3)
  -- (G-7: split by the `TreeTypes` facts in force)
  let under (alt0 : Eqs) (gs' : List Expr) (es : List Expr) : IO Unit := do
    for alt in (if cx.tree then treeSplit env eqs alt0 else [alt0]) do
      let (eqs', es') := extendScope eqs (if cx.subst then alt else alt.filter (!isSubstFact ·)) es
      if cx.guards && !gs'.isEmpty then
        let ms ← cx.msets.get
        if gs'.any (guardFalse ms env eqs') then continue
      for x in es' do walkAt pos fl eqs' gs' x
  -- a method-set guard the axiom's classes decide false (G-2)
  let gFalse (cond : Expr) : IO Bool := do
    if !cx.guards then return false
    return guardFalse (← cx.msets.get) env eqs (pureOf cond)
  match e with
  | .forallE _ d b _ =>
    let nondep := !b.hasLooseBVar 0
    walkAt (!pos) (pushFlip fl (if nondep && isVarApp b then 1 else 0)) eqs gs d
    match memForall? b with
    | some (xs, body) =>
      -- `∀ x ∈ [a, ...], P x`: walk `P a`, ... (the membership proof instantiated by a dummy)
      for x in xs do go (body.instantiate #[dummy, x])
    | none =>
      let b' ← inst d b
      if nondep then
        -- `c → P` with `c` a false method-set guard: `True`
        if ← gFalse d then return
        let gs' := gs ++ guardsOf d
        for alt in alts d do under alt gs' [b']
      else go b'
  | .lam _ d b _ => go d; go (← inst d b)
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
        let l := args[n-2]!; let r := args[n-1]!
        walkAt (!pos) (pushFlip fl (if isVarApp r then 1 else 0)) eqs gs l
        -- `⌜c⌝ -∗ P` / `⌜c⌝ → P` with `c` a false method-set guard: `True`
        if ← gFalse l then return
        let gs' := gs ++ guardsOf l
        for alt in alts l do under alt gs' [r]
        return
      if ((c == nSep || c == nAnd) && n == 4) || (c == ``And && n == 2) then
        let cs := conjuncts e
        let as := if cx.tyeq then cs.foldl (fun a l => prodAlts a (eqAlts env l)) [[]] else [[]]
        let gs' := gs ++ cs.flatMap guardsOf
        for alt in as do under alt gs' cs
        return
      if (c == ``ite || c == ``dite) && n == 5 then
        go args[0]!; go args[1]!; go args[2]!
        -- `if c then A else B` with `c` a false method-set guard: `B`
        unless ← gFalse args[1]! do
          for alt in (if cx.tyeq then propAlts env args[1]! else [[]]) do
            under alt (gs ++ guardsOf args[1]!) [args[3]!]
        go args[4]!
        return
      -- a `match` on a constructor (`GoInterface.ok ⟨T, v⟩` after a G-1 substitution): its branch
      if cx.tyeq && cx.subst && (e.find? fun x => x.isConstOf nIfaceOk || x.isConstOf nIfaceMkOk).isSome &&
          Meta.isMatcherCore env c then
        let r ← try _root_.runMeta env (do
            match ← Meta.reduceMatcher? e with
            | .reduced e' => pure (some e'.headBeta)
            | _ => pure none)
          catch _ => pure none
        if let some e' := r then go e'; return
      if bothWays.contains c then
        for a in args do walkAt pos (pushFlip fl 2) eqs gs a
        return
      -- `∀ _ : φ, P` in the logic: its domain is an assumption, as `→`'s (`.forallE` above); an `∃`'s is claimed
      if c == nForall && n == 4 then
        walkAt (!pos) (pushFlip fl 0) eqs gs args[2]!
        match args[3]!.consumeMData with
        | .lam _ d b _ => go (← inst d b)
        | p => go p
        return
      if (c == nForall || c == nExists) then
        for a in args do go a
        return
      -- G-8: `callerSupplied P`: `P` walked with its interface methods tagged `cs`, naming the innermost
      -- definition enclosing this occurrence (`prov`; `-`: the statement itself)
      if c == nCallerSupplied && cx.csTag && n ≥ 1 then
        for a in args[:n-1] do go a
        cx.csVia.set (if prov.isEmpty then "-" else prov)
        try go args[n-1]! finally cx.csVia.set csVia
        return
      if c == nFunctions && n ≥ 4 then
        for f in branches args[2]! do add "func" (funcKey env f args[3]!) (funcImplName f)
      else if c == nMethods && n ≥ 4 then
        meth args[2]! args[3]! false
      else if c == nFuncResolve && n ≥ 2 then
        for f in branches args[n-2]! do add "func" (funcKey env f args[n-1]!) (funcImplName f)
      else if c == nMethodResolve && n ≥ 2 then
        meth args[n-2]! args[n-1]! true
      match env.find? c with
      | some (.opaqueInfo oi) =>
        if oi.type.getForallBody.consumeMData.getAppFn.isConstOf `Perennial.val then cx.opaqueVals.modify (·.insert c)
      | _ => pure ()
      let unfolded ← if targets.contains c then pure false else do
        if ← reaches env cx.rmemo c cx.extStep then
          if !e.hasLooseBVars then
            -- a closed term (its variables renamed canonically): its dependencies cached
            let (ce, ceqs) := canon e eqs
            match unfoldHead? env ce with
            | none => pure false
            | some e' =>
              cx.stats.modify fun m => m.insert c (m.getD c 0 + 1)
              let key : CacheKey := (ce, pos, fl, ceqs, ← cx.msetFp.get, ← cx.csVia.get)
              let found ← match (← cx.cache.get)[key]? with
                | some r => pure (some r)
                | none =>
                  if (← cx.fuel.get) = 0 then cx.trunc.set true; pure none
                  else
                    cx.fuel.modify (· - 1)
                    let acc' ← IO.mkRef ({} : DepSet)
                    let seen' ← IO.mkRef ({} : Std.HashSet SeenKey)
                    let t0 ← cx.trunc.get
                    cx.trunc.set false
                    -- `--trace`: the occurrences of this term, relative to it
                    let (st0, tr0) := (← cx.stack.get, ← cx.traces.get)
                    if cx.trace then cx.stack.set []; cx.traces.set #[]
                    walk cx acc' seen' c.toString pos fl ceqs [] e'.headBeta
                    if cx.trace then
                      let mine := (← cx.traces.get).foldl (fun a t =>
                        if a.contains t || (a.filter (·.1 == t.1)).size ≥ traceCap then a else a.push t) #[]
                      cx.tcache.modify (·.insert key mine)
                      cx.stack.set st0; cx.traces.set tr0
                    let r := (← acc'.get, ← cx.trunc.get)
                    cx.trunc.set (t0 || r.2)
                    -- a truncated walk is not cached (a later walk may have fuel left)
                    unless r.2 do cx.cache.modify (·.insert key r)
                    pure (some r)
              if cx.trace then
                let pre := (← cx.stack.get).reverse ++ [c.toString]
                for (h, rel) in (← cx.tcache.get).getD key #[] do
                  cx.traces.modify (·.push (h, pre ++ rel))
              match found with
              | some (ds, tr) =>
                if tr then cx.trunc.set true
                for (k, d) in ds do acc.modify (·.add k d)
                pure true
              | none => pure false
          else
            match unfoldHead? env e with
            | none => pure false
            | some e' =>
              cx.stats.modify fun m => m.insert c (m.getD c 0 + 1)
              if (← cx.fuel.get) = 0 then cx.trunc.set true; pure false
              else
                cx.fuel.modify (· - 1)
                if cx.trace then cx.stack.modify (c.toString :: ·)
                walk cx acc seen c.toString pos fl eqs [] e'.headBeta
                if cx.trace then cx.stack.modify List.tail
                pure true
        else pure false
      unless unfolded do
        for a in args do go a
    | _ =>
      go fn
      for a in args do go a
  | _ => pure ()

/-- The leading binders of a type: instance class types, hypothesis types, other binder types and
the conclusion; a hypothesis `x ∈ [a, ...]` on a binder `x` is not a hypothesis but a range: the
others and the conclusion are given once per element (`∀ f ∈ [init.«0»], ...`). A binder whose type
can hold an interface value (`needsNameP`) is a free variable of its own (`_pinA.i`), the others
the dummy. -/
def splitBinders (env : Environment) (tyeq : Bool) (tree : Bool) (ty : Expr) :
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
      -- the binders as the dummy (the walk's terms closed), or a variable of their own; the
      -- classes keep their fvars
      let mut ds := #[]
      for x in xs, i in [0:xs.size] do
        let d ← x.fvarId!.getDecl
        ds := ds.push (if tyeq && !d.binderInfo.isInstImplicit &&
            (needsNameP env d.type || (tree && predNeedsName env d.type))
          then mkFVar ⟨.num `_pinA i⟩ else dummy)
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

/-! ### Witnesses (etcd-grove#94 `dyn`, change 3)

A **witness** of an axiom is a theorem that is the axiom's statement with its `opaque` constants
replaced by closed terms: proved in every instance, it says that interpreting the opaques as those
terms turns the axiom into a theorem, so no choice of the function table refutes it, which the
syntactic `dyn` rule only approximates. A valid witness clears the axiom's `dyn`/`dyn-cb` findings.
Checked mechanically, whatever its name (coordinator-E, #94 7746664961):

- **the statement**: in the axiom's conclusion (as written, unfolding nothing), every application
  of an `opaque` constant `c a₁ … aₖ` is replaced by a metavariable; the witness's binders become
  metavariables in the axiom's context; the two must be definitionally equal (`isDefEq`, at
  instance transparency); and each opaque must then have been replaced by one closed term: every
  occurrence's value depends on no variable but its own arguments (`GooseExts`, ...), and all are
  `λ a₁ … aₖ, t` for the same `t`; and only an opaque **function body** may be replaced: an `opaque`
  of type `val` (`isValOpaque`: a trusted `X.impl`, a goose `X.init`). Any other opaque the statement
  names (a predicate, `vecLabels`; a ghost name; a type) must be the witness's own, unchanged:
  replacing a predicate by `True` would prove the statement of a different predicate, not the axiom's
  post over the real function's body (#94 batch S). A candidate matching only by replacing one is
  rejected as `replaces opaques that are not function bodies`. `--witness-any-opaque` lifts this, for
  comparison;
- **the axioms**: `collectAxioms` of the witness (as `#print axioms`) is within `propext`,
  `Classical.choice`, `Quot.sound`;
- **the hypotheses**: a binder of the witness left unassigned is a hypothesis; each must be the type
  of one of the axiom's own binders (definitionally), or a class the translation generates (declared
  in a `Code` module: a package's `Assumptions`, a type's `TypeAssumptions`; or `FuncUnfold`/
  `MethodUnfold`), or an allowed framework class (`witnessFrameworkClasses`: `go.Semantics` only,
  below), or a `Prop` that is a function's spec (`F.spec`) whose every positive table entry
  is pinned, by the classes the witness takes, to a translated body (a spec proved over the real
  code); any other binder (a value the axiom does not fix) fails.

The candidates: `<axiom>_witness`, then the theorems of the axiom's module, of the modules it
imports and of the modules importing it, whose conclusion has the axiom's head (or its
interpretation, below) and every constant of the axiom's statement but its opaques.

**G-6, shared interpretations of sealed opaques** (coordinator-E, #94 7761141087, 7763783123). A
non-`val` opaque `c` (a sealed predicate, `prometheus.vecLabels`; a registry, `grpcReqModelOf`) may be
given one **interpretation**: a definition named `c.interp` (`Name.str c "interp"`, unique in an
environment by construction) whose type is `c`'s (definitionally, at `c`'s universe parameters, the
same number of them; otherwise it is ignored and reported, `interpBad`). A witness may then read `c`
as `c.interp`: a witness whose statement names the constant `c.interp` is matched against the axiom's
statement with every occurrence of `c` replaced by `c.interp` (the constant itself: `.const c ls` by
`.const c.interp ls`, binders included), so `c` is replaced by exactly `c.interp` or not at all; a
witness that replaces `c` by anything else (`fun _ => True` beside a `c.interp`) fails, reported as
`c replaced by a term other than its interpretation c.interp`. Keeping `c` stays allowed: the
witness then holds for every reading of `c`.

An interpretation chosen for one axiom alone is unchecked (the reason only `val` opaques could be
replaced), so G-6 accepts it only **as a unit**, per Lean run (one environment): once every axiom of
the run is checked, for each `c` that some accepted witness read as `c.interp`, every axiom of the
run whose statement names `c` (`getUsedConstants`) must have a valid witness (keeping `c`, or reading
it as `c.interp`), its witness looked for even when it has no finding to clear. If one has none,
`c`'s interpretation is not a unit: every witness of the run that read `c` as `c.interp` is rejected
(`c's interpretation is not a unit: AX has no valid witness`; the axiom's other candidates are tried
with `c.interp` banned), and the check repeats until nothing changes (a rejected witness may break
another opaque's unit). Then, in that environment, every axiom naming `c` holds when `c := c.interp`
and the `val` opaques are the witnesses' bodies, which is what no choice of the table or of the
sealed predicate refutes. Per environment is enough: a result's axioms are all in its run's
environment, and `etc/pin-check.py` counts a witness only if it is valid in every run that walked
the axiom.

An interpretation may depend only on interpretations (coordinator-E #94 7776002453, ruling 3): if
`c.interp`'s value names a non-`val` opaque `d` (directly or through the values of definitions,
`interpDeps`: Perennial's entered, Lean's/Batteries'/Qq's/Iris's not, nor the unit's vocabulary
below), `d` must itself be read in the
run as an interpretation forming a unit, and the dependencies must be acyclic; otherwise `c` is banned
like a broken unit (`c.interp names the opaque d, which has no accepted interpretation`; `c.interp's
reading is cyclic`), within the same fixpoint. Then the readings compose, `d` first. Refinement (for
coordinator-E to confirm; QuePaxa's registry): a definition that occurs in the statement of some axiom
of the run naming `c` (the unit's vocabulary: `grpcReqModelOf GF T = some pbProposerMessageT` names the
record `pbProposerMessageT`) is not entered: a dependency through it is the axioms' own, present on
both sides of every witness, not a choice of the reading. Opaques are still checked even when the
axioms name them.

An axiom that reaches `c` only through the δ-closure of definitions (and of inductive types'
constructor types) without naming it is listed in `interpUnit`'s `interpReach` with its witness, if
any (searched as for any axiom: `c` does not occur in its statement, so a valid witness keeps it and
proves it for every reading of `c`). Ruling 1 gates those without one, in `etc/pin-check.py`
(`interp-reach` findings, against its baseline); this file only reports them.
`--no-unit` turns the unit rule off (for comparison). `--interps MODULE...` lists every
interpretation of the environment with its status and `interpDeps` (with `--axioms=FILE`, the
vocabulary of those axioms naming the opaque is used, without it every axiom's of the environment;
`interpDepsRaw`: without a vocabulary), and checks no axiom. -/

def leanAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The `opaque` constants of a term, with their universe levels. -/
def opaquesOf (env : Environment) (e : Expr) : Array (Name × List Level) := Id.run do
  let mut out := #[]
  for c in e.getUsedConstants do
    if let some (.opaqueInfo _) := env.find? c then
      if let some (.const _ ls) := e.find? (·.isConstOf c) then out := out.push (c, ls)
  return out

/-- The result of matching a witness: the unassigned binders, by kind. -/
structure WitMatch where
  classes : Array Expr := #[]
  hyps : Array Expr := #[]
  instTys : Array Expr := #[]
  subst : Array (Name × String) := #[]
  /-- the non-`val` opaques read as their interpretations (G-6) -/
  interps : Array Name := #[]

/-- Whether `c` is an `opaque` function body: of type `val` under its binders (a trusted `X.impl`, a
goose `X.init`), the only opaques a witness may replace ("Witnesses"). -/
def isValOpaque (env : Environment) (c : Name) : Bool :=
  match env.find? c with
  | some (.opaqueInfo oi) => (stripForalls oi.type).getAppFn.isConstOf `Perennial.val
  | _ => false

/-- G-6: the name of an opaque's interpretation. -/
def interpName (c : Name) : Name := Name.str c "interp"

/-- G-6: `c.interp` if it is a valid interpretation of `c` (a definition of `c`'s type, at `c`'s
universe parameters), why not, or `none` if there is no `c.interp`. -/
def interpStatus (c : Name) : MetaM (Option (Except String Name)) := do
  let env ← getEnv
  let i := interpName c
  let some ci := env.find? c | return none
  let some ii := env.find? i | return none
  let .defnInfo _ := ii | return some (.error s!"{i} is not a definition")
  unless ii.levelParams.length == ci.levelParams.length do
    return some (.error s!"{i} has {ii.levelParams.length} universe parameters, {c} {ci.levelParams.length}")
  let t := ii.type.instantiateLevelParams ii.levelParams (ci.levelParams.map Level.param)
  unless ← (try isDefEq t ci.type catch _ => pure false) do
    return some (.error s!"{i}'s type {← ppExpr t} is not {c}'s, {← ppExpr ci.type}")
  return some (.ok i)

/-- `witnessMatch` over the axiom's statement with the interpretations `interps` (`(c, c.interp)`,
valid ones) of its non-`val` opaques: those whose `c.interp` the witness's statement names are read
as it (G-6, "Witnesses"); one of `banned` (an interpretation that is not a unit) fails the match. -/
def witnessMatch (axTy0 wTy : Expr) (wval : Bool := true) (interps : Array (Name × Name) := #[])
    (banned : Std.HashMap Name String := {}) : MetaM (Except String WitMatch) := do
  let env ← getEnv
  let wUsed := wTy.getUsedConstants
  let useI := interps.filter fun (_, i) => wUsed.contains i
  for (c, _) in useI do
    if let some s := banned[c]? then return .error s
  let axTy := if useI.isEmpty then axTy0 else axTy0.replace fun e => match e with
    | .const c ls => (useI.find? (·.1 == c)).map fun (_, i) => Expr.const i ls
    | _ => none
  let ops := (opaquesOf env axTy).map (·.1)
  forallTelescope axTy fun xs ca => do
    -- every application of an opaque, `c a₁ … aₖ`, a metavariable (in the axiom's context)
    let occs ← IO.mkRef (#[] : Array (Name × Array Expr × Expr × Expr))
    let ca' ← Meta.transform ca (pre := fun e => do
      match e.getAppFn with
      | .const c _ =>
        -- only the function bodies (`isValOpaque`) are holes; any other opaque stays itself, so the
        -- witness must state it unchanged (its arguments may still hold holes)
        if ops.contains c && (!wval || isValOpaque env c) then
          let mv ← mkFreshExprMVar (← inferType e)
          occs.modify (·.push (c, e.getAppArgs, mv, e))
          return .done mv
        return .continue
      | _ => return .continue)
    let (ms, bis, cw) ← forallMetaTelescope wTy
    unless ← isDefEq ca' cw do return .error "statement differs"
    let mut r : WitMatch := { interps := useI.map (·.1),
                              subst := useI.map fun (c, i) => (c, i.toString) }
    -- each opaque replaced by one closed term: the value of `c a₁ … aₖ` depends on the arguments only
    let mut closed : Std.HashMap Name Expr := {}
    for (c, as, mv, e0) in ← occs.get do
      let v ← instantiateMVars mv
      if v.hasMVar then return .error s!"{c}'s replacement is not determined"
      -- (`wval` off, for comparison and for `findWitness`'s report) an opaque that is not a function
      -- body, kept as it is: nothing substituted
      if !isValOpaque env c && v.headBeta == e0 then continue
      let afv := (as.filter (·.isFVar)).toList.eraseDups.toArray
      -- an instance argument the opaque does not take, used only where it reduces away
      -- (`intoVal ()` takes `GoGlobalContext`): the subterms naming it put in weak head normal form
      let isBad (f : FVarId) : Bool := !afv.contains (.fvar f)
      let v ← if !v.hasAnyFVar isBad then pure v else
        Meta.transform v (post := fun e => do
          if e.hasAnyFVar isBad then
            let e' ← withTransparency .default (whnf e)
            if !e'.hasAnyFVar isBad then return .done e'
          return .continue)
      -- `g a₁ … aₖ` (the opaque's arguments as they are): the replacement is `g`
      let v := v.headBeta
      let k := as.size
      if k > 0 && v.getAppNumArgs ≥ k && v.getAppArgs.extract (v.getAppNumArgs - k) v.getAppNumArgs == as then
        let g := mkAppN v.getAppFn (v.getAppArgs.extract 0 (v.getAppNumArgs - k))
        if g.hasFVar then return .error s!"{c} not replaced by a closed term ({← ppExpr g})"
        match closed[c]? with
        | some t0 => unless t0 == g do return .error s!"{c} replaced by different terms"
        | none =>
          closed := closed.insert c g
          r := { r with subst := r.subst.push (c, toString (← ppExpr g)) }
        continue
      if v.hasAnyFVar (fun f => !afv.contains (.fvar f)) then
        let bad := (collectFVars {} v).fvarIds.filter (fun f => !afv.contains (.fvar f))
        let names ← bad.mapM fun f => do return toString (← f.getUserName)
        return .error s!"{c} not replaced by a closed term (its replacement {← ppExpr v} depends on the statement's variables {names.toList})"
      if !as.all (·.isFVar) && v.hasFVar then return .error s!"{c} applied to non-variables"
      let t ← mkLambdaFVars afv v
      match closed[c]? with
      | some t0 => unless t0 == t do return .error s!"{c} replaced by different terms"
      | none =>
        closed := closed.insert c t
        r := { r with subst := r.subst.push (c, toString (← ppExpr t)) }
    let mut axBinders : Array Expr := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      axBinders := axBinders.push x
      if d.binderInfo.isInstImplicit then r := { r with instTys := r.instTys.push d.type }
    for m in ms, bi in bis do
      let v ← instantiateMVars m
      unless v.isMVar do continue
      let t ← instantiateMVars (← inferType m)
      -- one of the axiom's own binders?
      let mut done := false
      for x in axBinders do
        if ← isDefEq t (← inferType x) then
          if ← isDefEq m x then done := true; break
      if done then continue
      -- a class binder (a synthetic metavariable, which `isDefEq` does not assign) whose type is the
      -- type of one of the axiom's own binders: the axiom's class, not an extra one
      if bi.isInstImplicit then
        let mut own := false
        for x in axBinders do
          if ← isDefEq t (← inferType x) then own := true; break
        unless own do r := { r with classes := r.classes.push t }
      else if ← isProp t then r := { r with hyps := r.hyps.push t }
      else return .error s!"binder of type {← ppExpr t} not fixed by the statement"
    return .ok r

/-- The candidates for an axiom's witness (see above). -/
def witnessCandidates (env : Environment) (importers : Std.HashMap Name (Array Name))
    (ax : Name) (axTy : Expr) : Array Name := Id.run do
  let mut out := #[]
  if let .str p s := ax then
    let w := Name.str p (s ++ "_witness")
    if (env.find? w).isSome then out := out.push w
  let some idx := env.getModuleIdxFor? ax | return out
  let m := env.header.moduleNames[idx.toNat]!
  let ops := (opaquesOf env axTy).map (·.1)
  let need := axTy.getUsedConstants.filter (!ops.contains ·)
  let head := (stripForalls axTy).getAppFn.constName?
  let mut mods : Array Name := #[m]
  for i in env.header.moduleData[idx.toNat]!.imports do mods := mods.push i.module
  mods := mods ++ importers.getD m #[]
  for mn in mods do
    let some j := env.getModuleIdx? mn | continue
    for c in env.header.moduleData[j.toNat]!.constNames do
      if c == ax || out.contains c then continue
      let some (.thmInfo ti) := env.find? c | continue
      let wh := (stripForalls ti.type).getAppFn.constName?
      -- (G-6: an axiom whose head is an opaque `c` has witnesses headed by `c.interp`)
      if wh != head && wh != head.map interpName then continue
      let used := ti.type.getUsedConstants
      if need.all used.contains then out := out.push c
  return out

def classDeclaredInCode (env : Environment) (t : Expr) : Bool :=
  match classHead? t with
  | some c => c == nFuncUnfold || c == nMethodUnfold || (modName env c).components.contains `Code
  | none => false

/-- The framework classes a witness may take as hypotheses beyond the axiom's own binders (a class
binder the axiom does not take, left unassigned by the match): exactly these, by name (#94, after
7746664961).

- `go.Semantics` (`Perennial/Golang/Defn.lean`): the Go language semantics, the class every result
  and every function's spec is stated under (Lean drops it from an axiom whose statement names no
  table entry, `init_0_implOk`, `X_initOk`, `histogram.Observe.implOk`, while a theorem in the same
  section keeps it). It carries the function table `sem_fn` but pins no entry of a Go package of this
  repository: its fields (`PreSemantics`, `ChanSemantics`, `StringSemantics`) are Perennial's model of
  the language, whose only `FuncUnfold`s are the builtins (`go.make1/2`, `go.len`, `go.cap`,
  `go.close`) and Perennial's own `channel`/`strings` packages, pinned to their bodies in every
  instance of the class. Those pins count for the witness's spec hypotheses like the axiom's own (as
  `go.Semantics` already counts among an axiom's pins, "What it guards"), and nothing else does.

Not listed, so still rejected: any other class (a `Prop` class of a law, `Inhabited`, ...); a value
binder; a `Prop` that is not a spec over translated bodies (`checkSpecHyp`).

What such a witness shows, precisely: the axiom (opaques read as the closed terms) at every value of
its binders that has an instance of the extra class. For `go.Semantics` that is every instance a
result is stated in (every linked result takes it), not every value of `GooseExts`/`GooseInterp`/...
(a `GooseInterp` whose steps contradict the language's laws has none). A package's `Assumptions`
taken beyond the axiom's binders (allowed above since 7746664961) is read the same way. Adding
`[go.Semantics]` to the axiom itself (`include sem`: it only weakens the axiom, every caller has the
instance) would close that gap; the gate does not require it. -/
def witnessFrameworkClasses : List Name := [`Perennial.go.Semantics]

def classAllowedInWitness (env : Environment) (t : Expr) : Bool :=
  classDeclaredInCode env t || match classHead? t with
    | some c => witnessFrameworkClasses.contains c
    | none => false

/-- A `Prop` hypothesis of a witness: a function's spec over translated bodies (see above). -/
def checkSpecHyp (cx : Ctx) (cmemo : ClassMemo) (pinTys : Array Expr) (t : Expr) :
    IO (Option String) := do
  let env := cx.env
  let some hc := t.consumeMData.getAppFn.constName? | return some "hypothesis is not a spec"
  unless hc.isStr && hc.getString! == "spec" do return some s!"hypothesis {hc} is not a spec"
  let ps ← pinSet env cmemo pinTys
  let acc ← IO.mkRef ({} : DepSet)
  let seen ← IO.mkRef ({} : Std.HashSet SeenKey)
  let f0 ← cx.fuel.get
  cx.fuel.set 20000
  walk cx acc seen "" true [] [] [] t
  cx.fuel.set f0
  for ((kind, key), d) in (← acc.get) do
    unless d.pos do continue
    if kind == "dyn" || kind == "cs" then return some s!"{hc} claims the interface method {key}"
    match ps.pinImpl kind key with
    | some "translated" => pure ()
    | some i => return some s!"{hc}: {key} is pinned to a {i} body"
    | none => return some s!"{hc}: {key} is not pinned"
  return none

/-- A valid witness: its name, the opaques replaced (with their replacements), the classes it takes
that its axiom does not, and the non-`val` opaques it reads as their interpretations (G-6). -/
structure WitRes where
  name : Name
  subst : Array (Name × String)
  extra : Array String
  interps : Array Name

/-- G-6: the interpretation status of an opaque (cached). -/
def interpOf (cx : Ctx) (c : Name) : IO (Option (Except String Name)) := do
  if let some r := (← cx.interps.get)[c]? then return r
  let r ← try runMeta cx.env (interpStatus c) (hb := 200000000) catch e => pure (some (.error s!"error: {e}"))
  cx.interps.modify (·.insert c r)
  return r

/-- G-6: the valid interpretations `(c, c.interp)` of the non-`val` opaques a statement names. -/
def interpsOfType (cx : Ctx) (ty : Expr) : IO (Array (Name × Name)) := do
  let mut out := #[]
  for (c, _) in opaquesOf cx.env ty do
    if isValOpaque cx.env c then continue
    if let some (.ok i) ← interpOf cx c then out := out.push (c, i)
  return out

/-- A valid witness of the axiom, or the reasons the candidates failed; a candidate reading an opaque
of `banned` as its interpretation fails (G-6's unit rule). -/
def findWitness (cx : Ctx) (cmemo : ClassMemo) (importers : Std.HashMap Name (Array Name))
    (ax : Name) (banned : Std.HashMap Name String := {}) : IO (Option WitRes × Array (Name × String)) := do
  let env := cx.env
  let some ci := env.find? ax | return (none, #[])
  let interps ← interpsOfType cx ci.type
  let mut why := #[]
  for w in witnessCandidates env importers ax ci.type do
    let some (.thmInfo wi) := env.find? w | continue
    let axs ← runMeta env (collectAxioms w)
    let bad := axs.filter (!leanAxioms.contains ·)
    unless bad.isEmpty do why := why.push (w, s!"rests on {bad.toList}"); continue
    let r ← try runMeta env (withTransparency .instances (witnessMatch ci.type wi.type cx.wval interps banned)) (hb := 200000000)
      catch e => pure (.error s!"error: {e}")
    -- a candidate that matches only when a non-`val` opaque may be replaced: said so (the batch S
    -- restriction's report; G-6: by something other than its interpretation)
    let r ← match r with
      | .error s =>
        if !cx.wval || s != "statement differs" then pure r else
        let r' ← try runMeta env (withTransparency .instances (witnessMatch ci.type wi.type false interps banned)) (hb := 200000000)
          catch _ => pure (.error "")
        match r' with
        | .ok m' =>
          let nv := m'.subst.filter fun (c, _) => !isValOpaque env c && !m'.interps.contains c
          if nv.isEmpty then pure r else
          let mut msgs := #[]
          let mut plain := #[]
          for (c, v) in nv do
            match ← interpOf cx c with
            | some (.ok i) => msgs := msgs.push s!"{c} replaced by a term other than its interpretation {i} ({v})"
            | some (.error e) => msgs := msgs.push s!"{c} replaced by {v}, and {interpName c} is no interpretation of it: {e}"
            | none => plain := plain.push s!"{c} := {v}"
          unless plain.isEmpty do
            msgs := msgs.push s!"replaces opaques that are not function bodies (`val`): {plain.toList}"
          pure (.error ("; ".intercalate msgs.toList))
        | .error _ => pure r
      | .ok _ => pure r
    match r with
    | .error s => why := why.push (w, s)
    | .ok m =>
      let mut bad := none
      for c in m.classes do
        unless classAllowedInWitness env c do bad := some s!"takes a class {c.getAppFn} that is neither generated by the translation nor an allowed framework class"; break
      if bad.isNone then
        for h in m.hyps do
          if let some s ← checkSpecHyp cx cmemo (m.instTys ++ m.classes) h then bad := some s; break
      match bad with
      | some s => why := why.push (w, s)
      | none =>
        -- the classes the witness takes that the axiom does not (allowed, reported: #94, "a witness
        -- takes no class its axiom lacks")
        let extra := m.classes.map fun c => match classHead? c with
          | some n => n.toString
          | none => "?"
        return (some { name := w, subst := m.subst, extra, interps := m.interps }, why)
  return (none, why)

/-! ### The translate-closure rule (coordinator-E, #94 7757960341 item 2)

A pin to a translated body fixes the entry to that body, but the body calls other entries
(`FuncResolve`, `MethodResolve`): if one of those is pinned by no class the axiom takes, an instance
binding it to another body changes what the pinned function does, and can refute the axiom through it,
as for an entry the statement names. So, for every entry the conclusion claims (`concl`) that a class
of the axiom pins to a **translated** body (not `TrustedCode`, not an `opaque`: `implKind`), the body
(its head constant's value) is walked like a statement, polarity ignored (all a body calls is claimed),
and every function or method entry it names that no class of the axiom pins is a `closure`
dependency, with the pinned function whose body names it (`via`). An entry pinned to a translated body
is followed in turn (each body once per axiom); calls through an interface (`dyn`, the statement walk's
recognition, the named-interface rule included) are not entries: they are reported, not gated, as the
axiom's `dynClosure` (`dyn-closure` in `etc/pin-check.py`: the method, `.M` or `T.M` for a named interface
type `T`, and `via`, the pinned function whose body calls it; coordinator-E #94 7780689502 item 2).
A body's walk is cached across axioms (`Ctx.bcache`, by the `PinSet.ifaces` it ran under) and bounded
by `--fuel` per body; `maxClosureBodies` bodies per axiom (then `closureTrunc`). `--no-closure` turns it
off. -/

def maxClosureBodies : Nat := 20000

/-- The entries a translated body names (`func`/`method`, with their body constants), and whether its
walk was truncated. -/
def bodyDeps (cx : Ctx) (fuel : Nat) (b : Name) : IO (Array ((String × String) × Name) × Bool) := do
  let ifs ← cx.ifaces.get
  let ifp := hash ((ifs.toList.mergeSort (· ≤ ·)))
  if let some r := (← cx.bcache.get)[(b, ifp)]? then return r
  let some (.defnInfo d) := cx.env.find? b | return (#[], false)
  let (f0, t0, o0, m0, p0) := (← cx.fuel.get, ← cx.trunc.get, ← cx.opaqueVals.get, ← cx.msets.get, ← cx.msetFp.get)
  cx.fuel.set fuel; cx.trunc.set false; cx.msets.set {}; cx.msetFp.set (mixHash ifp 0xC105E)
  let acc ← IO.mkRef ({} : DepSet)
  let seen ← IO.mkRef ({} : Std.HashSet SeenKey)
  walk cx acc seen b.toString true [] [] [] d.value
  let tr ← cx.trunc.get
  cx.fuel.set f0; cx.trunc.set t0; cx.opaqueVals.set o0; cx.msets.set m0; cx.msetFp.set p0
  let mut out := #[]
  for ((kind, key), di) in (← acc.get) do
    if kind == "func" || kind == "method" then out := out.push ((kind, key), di.impl)
    -- an interface call (`dyn-closure`, a report): `.M`, or `T.M` for a named interface type `T`
    else if kind == "dyn" then out := out.push (("dyn", di.ulyTy ++ key), .anonymous)
  let r := (out.qsort (fun a b => a.1.2 < b.1.2), tr)
  cx.bcache.modify (·.insert (b, ifp) r)
  return r

/-- The translate-closure rule's findings for an axiom: `(kind, key, via, implName)` for each entry a
translated body pinned by the axiom's classes names (transitively) that they do not pin; `(method, via)`
for each call through an interface in those bodies (`dynClosure`); the number of bodies walked; whether
it was truncated. -/
def closureOf (cx : Ctx) (fuel : Nat) (pins : PinSet) (roots : Array (String × String)) :
    IO (Array (String × String × String × Name) × Array (String × String) × Nat × Bool) := do
  let follow (kind key : String) : Option Name :=
    if pins.pinImpl kind key == some "translated" then
      match pins.pinBody kind key with
      | some b => if b.isAnonymous then none else some b
      | none => none
    else none
  let mut todo : Array (Name × String) := #[]
  for (kind, key) in roots do
    if let some b := follow kind key then todo := todo.push (b, key)
  let mut visited : Std.HashSet Name := {}
  let mut found : Std.HashSet (String × String) := {}
  let mut rows := #[]
  let mut dyns : Array (String × String) := #[]
  let mut dynSeen : Std.HashSet (String × String) := {}
  let mut tr := false
  while !todo.isEmpty do
    let (b, via) := todo.back!
    todo := todo.pop
    if visited.contains b then continue
    if visited.size ≥ maxClosureBodies then tr := true; break
    visited := visited.insert b
    let (ds, t) ← bodyDeps cx fuel b
    if t then tr := true
    for ((kind, key), impl) in ds do
      if kind == "dyn" then
        unless dynSeen.contains (key, via) do
          dynSeen := dynSeen.insert (key, via)
          dyns := dyns.push (key, via)
      else if pins.pins kind key then
        if let some b' := follow kind key then
          unless visited.contains b' do todo := todo.push (b', key)
      else unless found.contains (kind, key) do
        found := found.insert (kind, key)
        rows := rows.push (kind, key, via, impl)
  return (rows, dyns, visited.size, tr)

/-- An axiom's walk, before its witness is decided (G-6: witnesses are decided per run, as a unit,
once every axiom is walked): its JSON fields, and whether it needs a witness (an interface-method
claim or an `opaque` body). -/
structure AxRes where
  name : Name
  fields : List (String × Json)
  needWit : Bool

/-- The `ax` record of a walk with its witness. -/
def axJson (r : AxRes) (wit : Option WitRes) (why : Array (Name × String)) : Json :=
  Json.mkObj (r.fields ++ [
    ("witness", match wit with | some w => Json.str w.name.toString | none => Json.null),
    ("witnessSubst", match wit with
      | some w => Json.arr (w.subst.map fun (c, v) => Json.arr #[Json.str c.toString, Json.str v])
      | none => Json.null),
    ("witnessExtraClasses", match wit with
      | some w => Json.arr (w.extra.map Json.str)
      | none => Json.null),
    ("witnessInterps", match wit with
      | some w => Json.arr (w.interps.map (Json.str ·.toString))
      | none => Json.null),
    ("witnessRejected", Json.arr (why.map fun (w, s) => Json.arr #[Json.str w.toString, Json.str s]))])

def checkAxiom (cx : Ctx) (fuel : Nat) (cmemo : ClassMemo) (n : Name) : IO (Except Json AxRes) := do
  let env := cx.env
  let some ci := env.find? n | return .error (Json.mkObj [("t", "absent"), ("name", n.toString)])
  let t0 ← IO.monoMsNow
  let (inst, insts) ← splitBinders env cx.tyeq cx.tree ci.type
  let pins ← pinSet env cmemo inst
  cx.fuel.set fuel; cx.trunc.set false; cx.opaqueVals.set {}
  cx.msets.set pins.msets
  cx.ifaces.set (if cx.uly then pins.ifaces else {})
  -- the method sets the guards are decided by, and the named interface types: part of the cache key
  -- (`CacheKey`)
  let fpList := (pins.msets.toList.map fun (k, ids) => k ++ ":" ++ ",".intercalate (ids.toList.mergeSort (· ≤ ·))).mergeSort (· ≤ ·)
  let ifList := if cx.uly then pins.ifaces.toList.mergeSort (· ≤ ·) else []
  cx.msetFp.set (mixHash (if cx.guards then hash fpList else 0) (hash ifList))
  let accH ← IO.mkRef ({} : DepSet)
  let accC ← IO.mkRef ({} : DepSet)
  let seenH ← IO.mkRef ({} : Std.HashSet SeenKey)
  let seenC ← IO.mkRef ({} : Std.HashSet SeenKey)
  for (hyps, other, concl) in insts do
    for h in hyps do walk cx accH seenH "" true [] [] [] h
    for o in other do walk cx accC seenC "" false [] [] [] o
    -- the hypotheses' type facts hold in the conclusion
    let alts0 := if cx.tyeq then hyps.foldl (fun a h => prodAlts a (eqAlts env h)) [[]] else [[]]
    -- (G-7: split by the hypotheses' `TreeTypes` facts)
    let alts := if cx.tree then alts0.flatMap (treeSplit env []) else alts0
    for alt in alts do
      let (eqs', cs) := extendScope [] (if cx.subst then alt else alt.filter (!isSubstFact ·)) [concl]
      -- the hypotheses' method-set conditions held in the conclusion (G-3)
      let hgs := hyps.toList.flatMap guardsOf
      unless cx.guards && hgs.any (guardFalse (← cx.msets.get) env eqs') do
        for c in cs do walk cx accC seenC "" true [] eqs' hgs c
  -- a method a type fact fixed (`dynT`, its key `T.m`): pinned, it is no finding; unpinned, it stays
  -- the interface-method finding it was (`dyn .m`, so that the rewrite only clears findings); both
  -- listed (`dyn-typed`) with the type
  let typed (ds : DepSet) : DepSet × Array ((String × String) × DepInfo) := Id.run do
    let mut out : DepSet := {}
    let mut info := #[]
    for ((kind, key), d) in ds do
      if kind == "dynT" then
        info := info.push ((kind, key), d)
        unless pins.pins "method" key do out := out.add ("dyn", "." ++ d.meth) d
      else if kind == "csT" then
        -- G-8: `T.m via D`, unpinned: `cs .m via D`
        let (k, via) := splitCs key
        info := info.push ((kind, key), d)
        unless pins.pins "method" k do out := out.add ("cs", "." ++ d.meth ++ csSep ++ via) d
      else out := out.add (kind, key) d
    return (out, info)
  let (dC, infoC) := typed (← accC.get)
  let (dH, _) := typed (← accH.get)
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
  for ((kind, key0), d) in infoC do
    let (key, csv) := if kind == "csT" then splitCs key0 else (key0, "")
    deps := deps.push (Json.mkObj (([("kind", Json.str (if kind == "csT" then "cs-typed" else "dyn-typed")),
      ("key", Json.str key), ("where", Json.str (if d.pos then "concl" else "pre")),
      ("pinned", toJson (pins.pins "method" key)), ("direct", toJson d.direct), ("impl", Json.str (implOf env d.impl)),
      ("implName", Json.str d.impl.toString), ("via", Json.str d.prov)] : List (String × Json)) ++
      (if kind == "csT" then [("csVia", Json.str csv)] else [])))
  let mut needWit := !(← cx.opaqueVals.get).isEmpty
  for ((kind, key0), d, wh) in all.qsort (fun a b => a.1.2 < b.1.2) do
    let iface := kind == "dyn" || kind == "cs"
    -- a `cs` row: its key `.M`, the caller-supplied predicate apart (`csVia`)
    let (key, csv) := if kind == "cs" then splitCs key0 else (key0, "")
    let pinned := !iface && pins.pins kind key
    let impl := if iface then "dyn" else implOf env d.impl
    if iface && wh == "concl" then needWit := true
    deps := deps.push (Json.mkObj (([("kind", kind), ("key", key), ("where", wh),
      ("pinned", pinned), ("direct", d.direct),
      ("impl", impl), ("implName", d.impl.toString), ("via", d.prov)] : List (String × Json)) ++
      (if d.ulyTy.isEmpty then [] else [("ulyType", Json.str d.ulyTy)]) ++
      (if kind == "cs" then [("csVia", Json.str csv)] else [])))
  let trunc ← cx.trunc.get
  let opaques ← cx.opaqueVals.get
  -- the translate-closure rule, from the claimed entries (and the typed methods) a class pins
  let roots : Array (String × String) :=
    (all.filterMap fun ((kind, key), d, wh) =>
      if wh == "concl" && d.pos && (kind == "func" || kind == "method") then some (kind, key) else none) ++
    (infoC.filterMap fun ((kind, key), d) =>
      if d.pos then some ("method", if kind == "csT" then (splitCs key).1 else key) else none)
  let (crows, cdyns, cbodies, ctrunc) ← if cx.closure then closureOf cx fuel pins roots else pure (#[], #[], 0, false)
  return .ok { name := n, needWit, fields := [("t", "ax"), ("name", n.toString), ("module", (modName env n).toString),
    ("deps", Json.arr deps), ("trunc", trunc), ("npins", toJson pins.size),
    ("pinClasses", Json.arr ((inst.filterMap fun t => match t.getAppFn with
      | .const c _ => some (Json.str c.toString) | _ => none))),
    ("opaqueVals", Json.arr (opaques.toArray.map (Json.str ·.toString))),
    ("closure", Json.arr (crows.map fun (kind, key, via, impl) => Json.mkObj [("kind", kind), ("key", key),
      ("via", via), ("impl", implOf env impl), ("implName", impl.toString)])),
    ("dynClosure", Json.arr (cdyns.map fun (key, via) => Json.mkObj [("key", key), ("via", via)])),
    ("closureBodies", toJson cbodies), ("closureTrunc", ctrunc),
    ("ms", toJson ((← IO.monoMsNow) - t0))] }

/-! ### G-6's unit rule, per run (see "Witnesses") -/

/-- The opaques of `tg` a constant reaches through the δ-closure of definitions (their values), of
inductive types (their constructors' types), and of the types of opaques and axioms not in `tg`,
without unfolding opaques' values or entering theorems (G-6's `interpReach`).

An opaque's or an axiom's type is walked (#94 7786436695): its type is all an importer knows of it,
and it can carry a body: `opaque hide : {p : Nat → Prop // p = g6PDef}` (the shape of
`irreducible_def`) makes `hide.1` provably `g6PDef`, so a statement naming `hide` constrains what
`g6PDef` reaches as much as one naming `g6PDef`; not walking it hid that reach. An opaque's value is
not walked (no proof can unfold it), and a target opaque of `tg` stays a target, not walked into. A
theorem's type is not walked: it is proved, so a statement naming a theorem (a proof term) assumes
nothing through it. -/
def constReach (env : Environment) (tg : Std.HashSet Name)
    (memo : IO.Ref (Std.HashMap Name (Array Name))) (k : Name) : IO (Array Name) := do
  if tg.contains k then return #[k]
  if let some r := (← memo.get)[k]? then return r
  let subsOf (n : Name) : Array Name := match env.find? n with
    | some (.defnInfo d) => d.value.getUsedConstants
    | some (.opaqueInfo o) => o.type.getUsedConstants
    | some (.axiomInfo a) => a.type.getUsedConstants
    | some (.inductInfo i) => i.ctors.foldl (fun acc ct => match env.find? ct with
        | some cc => acc ++ cc.type.getUsedConstants
        | none => acc) #[]
    | _ => #[]
  let merge (acc ys : Array Name) : Array Name := ys.foldl (fun a y => if a.contains y then a else a.push y) acc
  -- an iterative depth-first walk (the δ-closure is deep; `lean --run` interprets this file): each
  -- frame is a constant, its successors, the next one to visit and what it reaches so far
  let mut stack : Array (Name × Array Name × Nat × Array Name) := #[(k, subsOf k, 0, #[])]
  let mut onStack : Std.HashSet Name := ({} : Std.HashSet Name).insert k
  while h : stack.size > 0 do
    let (n, subs, i, acc) := stack[stack.size - 1]
    if hi : i < subs.size then
      let x := subs[i]
      stack := stack.set! (stack.size - 1) (n, subs, i + 1, acc)
      if tg.contains x then
        stack := stack.set! (stack.size - 1) (n, subs, i + 1, merge acc #[x])
      else if let some r := (← memo.get)[x]? then
        stack := stack.set! (stack.size - 1) (n, subs, i + 1, merge acc r)
      else if !onStack.contains x then
        stack := stack.push (x, subsOf x, 0, #[])
        onStack := onStack.insert x
    else
      stack := stack.pop
      onStack := onStack.erase n
      memo.modify (·.insert n acc)
      if hs : stack.size > 0 then
        let (n', subs', i', acc') := stack[stack.size - 1]
        stack := stack.set! (stack.size - 1) (n', subs', i', merge acc' acc)
  return (← memo.get).getD k #[]

/-- G-6: the modules whose definitions the dependency walk of an interpretation does not enter
(`interpDeps`): Lean's, its standard library's, Batteries', Qq's and Iris's, which declare no Go
package's sealed opaque. Perennial's are entered (its Go packages' models declare some). -/
def interpDepStop : List Name := [`Init, `Std, `Lean, `Lake, `Batteries, `Qq, `Iris, `IrisMath]

/-- G-6: the non-`val` opaques an interpretation `i` depends on: those its value names, directly or
through the values of definitions it names (transitively; not entering `interpDepStop`'s modules, nor
inductive types, theorems, axioms or opaques, nor the definitions of `atoms`: the unit's own
vocabulary, the constants of the statements of the run's axioms naming the opaque, refinement of
#94 7776002453 ruling 3, see "Witnesses"). -/
def interpDeps (env : Environment) (i : Name) (atoms : Std.HashSet Name := {}) : Array Name := Id.run do
  let some (.defnInfo d) := env.find? i | return #[]
  let mut todo := d.value.getUsedConstants
  let mut seen : Std.HashSet Name := ({} : Std.HashSet Name).insert i
  let mut out := #[]
  while h : todo.size > 0 do
    let k := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains k then continue
    seen := seen.insert k
    match env.find? k with
    | some (.opaqueInfo _) => unless isValOpaque env k do out := out.push k
    | some (.defnInfo dk) =>
      let root := (modName env k).getRoot
      unless interpDepStop.contains root || atoms.contains k do todo := todo ++ dk.value.getUsedConstants
    | _ => pure ()
  return out.qsort (·.toString < ·.toString)

/-- The witnesses of a run's axioms under G-6's unit rule, and the rule's report (`interpUnit` per
interpreted opaque, `interpBad` per ignored `c.interp`). -/
def resolveWitnesses (cx : Ctx) (cmemo : ClassMemo) (importers : Std.HashMap Name (Array Name))
    (rs : Array AxRes) : IO (Std.HashMap Name (Option WitRes × Array (Name × String)) × Array Json) := do
  let env := cx.env
  let mut wit : Std.HashMap Name (Option WitRes × Array (Name × String)) := {}
  let mut banned : Std.HashMap Name String := {}
  for r in rs do
    if r.needWit then wit := wit.insert r.name (← findWitness cx cmemo importers r.name)
  -- the axioms naming each interpretable opaque
  let mut byC : Std.HashMap Name (Array Name) := {}
  for r in rs do
    let some ci := env.find? r.name | continue
    for (c, _) in ← interpsOfType cx ci.type do
      byC := byC.insert c ((byC.getD c #[]).push r.name)
  -- the unit's vocabulary per opaque: the constants of the statements of the axioms naming it
  let mut vocab : Std.HashMap Name (Std.HashSet Name) := {}
  for (c, axs) in byC do
    let mut v : Std.HashSet Name := {}
    for a in axs do
      if let some ci := env.find? a then
        for k in ci.type.getUsedConstants do v := v.insert k
    vocab := vocab.insert c v
  let depsOf (c : Name) : Array Name := interpDeps env (interpName c) (vocab.getD c {})
  let usedOf (wit : Std.HashMap Name (Option WitRes × Array (Name × String))) : Array Name := Id.run do
    let mut u := #[]
    for (_, (w, _)) in wit do
      if let some w := w then
        for c in w.interps do unless u.contains c do u := u.push c
    return u
  if cx.unit then
    repeat
      let mut ban : Option (Name × String) := none
      for c in usedOf wit do
        if banned.contains c then continue
        for a in byC.getD c #[] do
          unless wit.contains a do wit := wit.insert a (← findWitness cx cmemo importers a banned)
          if (wit.get! a).1.isNone then
            ban := some (c, s!"{c}'s interpretation is not a unit: {a} has no valid witness"); break
        if ban.isSome then break
      -- an interpretation depends only on opaques read as interpretations that are units, acyclically
      -- (coordinator-E, #94 7776002453 ruling 3: "an interpretation that leans on another unwitnessed
      -- opaque defeats the unit")
      if ban.isNone then
        let live := (usedOf wit).filter (!banned.contains ·)
        for c in live do
          for d in depsOf c do
            unless live.contains d do
              ban := some (c, s!"{interpName c} names the opaque {d}, which has no accepted interpretation"); break
          if ban.isSome then break
      if ban.isNone then
        -- a cycle: peel the interpretations whose dependencies are all peeled; one left is on or
        -- behind a cycle
        let live := (usedOf wit).filter (!banned.contains ·)
        let mut left := live
        let mut progress := true
        while progress do
          progress := false
          for c in left do
            if (depsOf c).all (!left.contains ·) then
              left := left.erase c; progress := true
        if let some c := left[0]? then
          let ds := (depsOf c).filter left.contains
          ban := some (c, s!"{interpName c}'s reading is cyclic: it names {ds.toList}, whose interpretations depend on it")
      let some (c, s) := ban | break
      banned := banned.insert c s
      -- the witnesses that read `c` as its interpretation: their axioms' candidates again
      for (a, (w, _)) in wit.toArray do
        if let some w := w then
          if w.interps.contains c then wit := wit.insert a (← findWitness cx cmemo importers a banned)
  -- the report
  let mut out := #[]
  for (c, r) in (← cx.interps.get).toArray.qsort (·.1.toString < ·.1.toString) do
    if let some (.error e) := r then
      out := out.push (Json.mkObj [("t", "interpBad"), ("opaque", c.toString), ("why", e)])
  let cs := (usedOf wit ++ banned.toArray.map (·.1)).toList.eraseDups.toArray.qsort (·.toString < ·.toString)
  if !cs.isEmpty then
    let tg : Std.HashSet Name := cs.foldl (·.insert ·) {}
    let memo ← IO.mkRef {}
    let mut reachOf : Std.HashMap Name (Array Name) := {}
    for r in rs do
      let some ci := env.find? r.name | continue
      let direct := ci.type.getUsedConstants
      let mut rc := #[]
      for k in direct do
        if tg.contains k then continue
        for y in ← constReach env tg memo k do
          unless direct.contains y || rc.contains y do rc := rc.push y
      reachOf := reachOf.insert r.name rc
    for c in cs do
      let wj (a : Name) (w : Option WitRes) : Json :=
        Json.mkObj [("axiom", a.toString), ("witness", match w with | some w => Json.str w.name.toString | none => Json.null)]
      let mut naming := #[]
      -- the `val` opaques the unit's witnesses replace by different terms (informational)
      let mut vals : Std.HashMap Name (Array String) := {}
      for a in byC.getD c #[] do
        unless wit.contains a do wit := wit.insert a (← findWitness cx cmemo importers a banned)
        naming := naming.push (wj a (wit.get! a).1)
        if let some w := (wit.get! a).1 then
          for (v, t) in w.subst do
            if isValOpaque env v then
              let ts := vals.getD v #[]
              unless ts.contains t do vals := vals.insert v (ts.push t)
      let conflicts := (vals.toArray.filter (·.2.size > 1)).qsort (·.1.toString < ·.1.toString)
      let mut reach := #[]
      for r in rs do
        unless (reachOf.getD r.name #[]).contains c do continue
        unless wit.contains r.name do wit := wit.insert r.name (← findWitness cx cmemo importers r.name banned)
        reach := reach.push (wj r.name (wit.get! r.name).1)
      out := out.push (Json.mkObj [("t", "interpUnit"), ("opaque", c.toString),
        ("interp", (interpName c).toString), ("unit", !banned.contains c),
        ("why", match banned[c]? with | some s => Json.str s | none => Json.null),
        ("naming", Json.arr naming), ("interpReach", Json.arr reach),
        ("interpDeps", Json.arr ((depsOf c).map (Json.str ·.toString))),
        ("valConflicts", Json.arr (conflicts.map fun (v, ts) => Json.arr #[Json.str v.toString, Json.arr (ts.map Json.str)]))])
  return (wit, out)

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let mut cfg : Cfg := {}
  for a in args do
    if let some d := a.dropPrefix? "--fuel=" then cfg := { cfg with fuel := d.toString.toNat! }
  let axFile := args.findSome? fun a => (a.dropPrefix? "--axioms=").map (·.toString)
  let testFile := args.findSome? fun a => (a.dropPrefix? "--test=").map (·.toString)
  let mods : Array Name := (args.filter (!·.startsWith "--")).toArray.map String.toName
  let out ← IO.getStdout
  let emit := fun (j : Json) => do out.putStrLn j.compress; out.flush
  let t0 ← IO.monoMsNow
  -- `--test=FILE`: the gate's own tests (`etc/pin-tests/`, `etc/pin-check.py --selftest`): the file
  -- is elaborated (its imports built), and its own axioms checked
  let interpsOnly := args.contains "--interps"
  if testFile.isNone && ((axFile.isNone && !interpsOnly) || mods.isEmpty) then
    IO.eprintln "usage: etc/PinCheck.lean (--axioms=FILE MODULE... | --test=FILE | --interps MODULE...) [--fuel=N] [--no-tyeq] [--no-msguard] [--no-uly-iface] [--no-closure] [--no-extstep] [--witness-any-opaque] [--no-unit] [--no-treetypes] [--no-cs] [--trace]"
    return 2
  let (env, names) ← match testFile, axFile with
    | some tf, _ => do
      let input ← IO.FS.readFile tf
      let some env ← Lean.Elab.runFrontend input {} (toString tf) `PinCheckTest
        | throw (IO.userError s!"{tf}: elaboration failed")
      let mut ns : Array Name := #[]
      for (n, ci) in env.constants.map₂.toList do
        if let .axiomInfo _ := ci then
          unless n.isInternal do ns := ns.push n
      pure (env, ns.qsort (·.toString < ·.toString))
    | none, f => do
      let env ← importModules (mods.map fun m => { module := m, importAll := true }) {} (loadExts := true)
      -- (`--interps` without `--axioms`: every axiom of the environment, for the vocabulary)
      let names ← if interpsOnly && f.isNone then
          pure (env.constants.toList.filterMap fun (n, ci) =>
            if (ci matches .axiomInfo _) && !n.isInternal then some n else none).toArray
        else do
          let ls ← IO.FS.lines (f.getD "")
          pure ((ls.filter (· ≠ "")).map String.toName)
      pure (env, names)
  let t1 ← IO.monoMsNow
  emit (Json.mkObj [("t", "imported"), ("ms", t1 - t0), ("modules", mods.size)])
  -- the modules importing each module (witness candidates)
  let mut importers : Std.HashMap Name (Array Name) := {}
  for mn in env.header.moduleNames, md in env.header.moduleData do
    for i in md.imports do importers := importers.insert i.module ((importers.getD i.module #[]).push mn)
  let rmemo ← IO.mkRef {}
  let cmemo ← IO.mkRef {}
  let cx : Ctx := { env, rmemo, cache := ← IO.mkRef {}, fuel := ← IO.mkRef 0,
                    trunc := ← IO.mkRef false, opaqueVals := ← IO.mkRef {}, stats := ← IO.mkRef {},
                    fresh := ← IO.mkRef 0, nmemo := ← IO.mkRef {},
                    tyeq := !args.contains "--no-tyeq", guards := !args.contains "--no-msguard",
                    subst := !args.contains "--no-subst",
                    msets := ← IO.mkRef {}, msetFp := ← IO.mkRef 0,
                    ifaces := ← IO.mkRef {}, uly := !args.contains "--no-uly-iface",
                    closure := !args.contains "--no-closure", bcache := ← IO.mkRef {},
                    extStep := !args.contains "--no-extstep",
                    wval := !args.contains "--witness-any-opaque",
                    trace := args.contains "--trace", stack := ← IO.mkRef [], traces := ← IO.mkRef #[],
                    tcache := ← IO.mkRef {},
                    interps := ← IO.mkRef {}, unit := !args.contains "--no-unit",
                    tree := !args.contains "--no-treetypes", csTag := !args.contains "--no-cs",
                    csVia := ← IO.mkRef "" }
  -- `--interps`: every interpretation of the environment, its status and dependencies (G-6), only
  if interpsOnly then
    -- (with `--axioms=FILE`: the unit's vocabulary from those axioms present that name the opaque)
    let vocabOf (c : Name) : Std.HashSet Name := Id.run do
      let mut v : Std.HashSet Name := {}
      for a in names do
        if let some ci := env.find? a then
          let us := ci.type.getUsedConstants
          if us.contains c then
            for k in us do v := v.insert k
      return v
    for (c, ci) in env.constants.toList do
      unless (ci matches .opaqueInfo _) && !isValOpaque env c do continue
      let some st ← interpOf cx c | continue
      emit (Json.mkObj [("t", "interpInfo"), ("opaque", c.toString),
        ("status", match st with | .ok _ => Json.str "ok" | .error e => Json.str e),
        ("interpDepsRaw", Json.arr ((interpDeps env (interpName c)).map (Json.str ·.toString))),
        ("interpDeps", Json.arr ((interpDeps env (interpName c) (vocabOf c)).map (Json.str ·.toString))),
        ("vocabAxioms", Json.arr ((names.filter fun a => (env.find? a).any (·.type.getUsedConstants.contains c)).map (Json.str ·.toString)))])
    return 0
  let mut n : Nat := 0
  -- every axiom walked first (a `walked` line each, for progress), then the witnesses decided as a
  -- unit (G-6) and the `ax` records emitted
  let mut rs : Array AxRes := #[]
  for nm in names do
    cx.stats.set {}
    match ← checkAxiom cx cfg.fuel cmemo nm with
    | .error j => emit j
    | .ok r =>
      rs := rs.push r
      emit (Json.mkObj [("t", "walked"), ("name", nm.toString)])
    if cx.trace then
      let ps : Std.HashSet String := (← cx.traces.get).foldl (fun a (h, p) => a.insert s!"{h} :: {" > ".intercalate p}") {}
      emit (Json.mkObj [("t", "trace"), ("name", nm.toString),
        ("paths", Json.arr (ps.toArray.qsort (· < ·) |>.map Json.str))])
      cx.traces.set #[]; cx.stack.set []
    if args.contains "--stats" then
      let top := (← cx.stats.get).toArray.qsort (fun a b => a.2 > b.2)
      emit (Json.mkObj [("t", "stats"), ("name", nm.toString),
        ("top", Json.arr ((top.extract 0 30).map fun (c, k) => Json.str s!"{k} {c}"))])
    n := n + 1
  let (wit, rep) ← resolveWitnesses cx cmemo importers rs
  for r in rs do
    let (w, why) := wit.getD r.name (none, #[])
    emit (axJson r w why)
  for j in rep do emit j
  emit (Json.mkObj [("t", "done"), ("axioms", toJson n), ("ms", (← IO.monoMsNow) - t1)])
  return 0
