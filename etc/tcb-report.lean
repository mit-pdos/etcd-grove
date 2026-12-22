/-
Trust base of this repository's proofs.  Not part of the lakefile; run with

    lake env lean --run etc/tcb-report.lean [--part=ROOT]... [--local=ROOT]... MODULE...  > tcb.json

(normally via `etc/tcb-report.py` and `etc/verified-code.py`, through
`etc/proof_roots.py`, which choose the modules: every `Link` and `Results` module, in
groups that can be imported together).  The roots are the theorems declared in the
given modules.  This repository's own declarations are those of the modules `Spec.*`,
`Proof.*` and, for each `--part=ROOT` (a module root of a project's part, as
`etc/goose.py` configures), `ROOT.Spec.*` and `ROOT.Proof.*`.  The modules of this repository
are those whose root is a `--local=ROOT` (the module roots of its Lake libraries); its Goose
translations, `Code.*`, `GeneratedProof.*` and a part root's `ROOT.Code.*`, `ROOT.GeneratedProof.*`.

For each root it computes what `#print axioms` computes -- the axioms its proof transitively depends on -- and, in addition, which
declarations along the way contain a `sorry` themselves (`#print axioms` only says
`sorryAx`).  One JSON object per line:

  {"t":"group"}       first: the run's lines follow; the indices below are the run's own
  {"t":"root", ...}   a root theorem: name, module, line, axioms (every axiom it
                      depends on, `sorryAx` included), sorries (the declarations
                      containing a `sorry` that it depends on), uses (the other
                      roots its proof uses: a linked result uses its callees'),
                      defs (this repository's definitions its *statement* is
                      written in terms of, transitively through their bodies),
                      opaques (the trusted `opaque` constants its statement and
                      the axioms it depends on reach: see `opaqueClosure`),
                      requires (the constants it depends on whose name ends with
                      a `--require=NAME`, by name: see "Criterion names" below);
                      axioms, defs and opaques as indices (`i`) of the axiom, def
                      and opaque lines below (written by name, each root repeated
                      some 900 axioms: 560 MB, a minute to write and two to parse,
                      2026-11-18); `etc/proof_roots.py`'s `load` gives them back as
                      names
  {"t":"axiom", ...}  every axiom some root depends on: i, name, module, line, doc,
                      fp (its statement's fingerprint, `meaningHash`, as a decimal string),
                      dfp (its deep fingerprint: the hash of its statement with this
                      repository's definitions its meaning reaches, see `deepFingerprints`),
                      mentions (the constants its statement mentions, definitions
                      unfolded as for `opaques`, whose name ends with a
                      `--mention=NAME`, by name)
  {"t":"dh", ...}     every constant of this repository some axiom's meaning reaches (the
                      nodes of the deep fingerprints): i, name, h (its `nodeHash`), d (the
                      nodes among its `opaqueDeps`, as indices of the run's `dh` lines)
  {"t":"sorry", ...}  every declaration containing a `sorry` some root depends on:
                      name, module, line, synthetic (an elaboration error)
  {"t":"def", ...}    every definition in some root's `defs`: i, name, module, line,
                      endLine, kind
  {"t":"opaque", ...} every `opaque` in some root's `opaques`: i, name, module, line, doc
  {"t":"errorf", ...} every constant some root depends on that steps into Perennial's
                      model of `fmt.Errorf` itself (see `isErrorfStep`): name, user (the
                      declaration it belongs to), module, line; a root's `errorf` lists
                      those it depends on, by name (read by `etc/errorf-wrap-check.py`)
  {"t":"body", ...}   every theorem of this repository's specs and proofs some root depends on
                      that steps into a Go function's body (`X.impl`) and is not a counted name's
                      (`bodySteps`): user (the declaration), module, line, impls (the bodies),
                      exposed (some root reaches it without passing a `<F>.wp_proof*`); read by
                      `etc/proof-names-check.py`
-/
import Lean
open Lean

def jstr (s : String) : String := (Json.str s).compress

/-- `mn` is `env.header.moduleNames`, read once (each read of it builds the array again:
0.76 ms, 30 of the largest run's seconds in this function, 2026-11-18). -/
def modOf (mn : Array Name) (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => mn[i.toNat]!
  | none => .anonymous

/-- The user-facing declaration an auxiliary constant (`_proof_n`, `match_n`, a
private name, ...) belongs to: the nearest enclosing constant with a source range. -/
partial def rootOf (env : Environment) (n : Name) (user := true) : Name × Nat :=
  let rec go (m : Name) : Option (Name × Nat) :=
    match m with
    | .anonymous => none
    | _ =>
      let here := if (env.find? m (skipRealize := true)).isSome then
          (declRangeExt.find? env m (level := .private)) else none
      match here with
      | some r => some (m, r.range.pos.line)
      | none => go m.getPrefix
  let un (m : Name) := if user then privateToUserName m else m
  match go n with
  | some (m, l) => (un m, l)
  | none => (un n, 0)

def ciExprs (ci : ConstantInfo) : List Expr :=
  ci.type :: (match ci.value? (allowOpaque := true) with | some v => [v] | none => [])

def hasSyntheticSorry (e : Expr) : Bool :=
  (e.find? fun e => e.isAppOfArity ``sorryAx 2 && e.appArg! == mkConst ``Bool.true).isSome

/-- What a constant's trust base is made of: the axioms it depends on, the constants
containing a `sorry` it depends on, and the constants stepping into Perennial's `fmt.Errorf`
model it depends on (`isErrorfStep`; not trust base, but a model step to review); and, in
`opaqueClosure`'s sets only, the trusted `opaque` constants its meaning reaches. -/
inductive Item where
  | ax (n : Name)
  | sorry (n : Name)
  | errorf (n : Name)
  | opq (n : Name)
  /-- a constant whose name ends with a `--require=NAME` (`closure`'s sets) -/
  | req (n : Name)
  /-- a constant whose name ends with a `--mention=NAME` (`opaqueClosure`'s sets) -/
  | mention (n : Name)
  deriving Inhabited, BEq, Hashable

def Item.tag : Item → Nat
  | .ax _ => 0 | .sorry _ => 1 | .errorf _ => 2 | .opq _ => 3 | .req _ => 4 | .mention _ => 5

def Item.name : Item → Name
  | .ax n | .sorry n | .errorf n | .opq n | .req n | .mention n => n

/-! **Criterion names** (`etc/tcb-report.py`'s collection lines `require NAME` and `nomention NAME`,
passed as `--require=NAME`, `--mention=NAME`). A constant matches `NAME` if its name ends with
`NAME`'s components (`raft.Step.wp_proof` matches `Perennial.EtcdGrove.raft.Step.wp_proof`). The
`--require` names reached are found by `closure` (what the proof depends on), the `--mention` names
by `opaqueClosure` (what a statement's meaning reaches: types, definitions' bodies, constructors;
not proofs). -/

/-- Whether the components of `n` end with those of `pat`. -/
def nameEndsWith : Name → Name → Bool
  | .anonymous, _ => true
  | .str p s, .str q t => s == t && nameEndsWith p q
  | .num p i, .num q j => i == j && nameEndsWith p q
  | _, _ => false

def matchesAny (pats : List Name) (n : Name) : Bool :=
  pats.any (nameEndsWith · n)

/-- An `Item`'s order, for the sorted arrays that represent sets of them. -/
def Item.lt (a b : Item) : Bool :=
  a.tag < b.tag || (a.tag == b.tag && Name.quickLt a.name b.name)

/-- The union of two sorted, duplicate-free arrays of `Item`s. -/
def mergeItems (a b : Array Item) : Array Item := Id.run do
  let mut out : Array Item := Array.mkEmpty (a.size + b.size)
  let mut i := 0
  let mut j := 0
  while i < a.size || j < b.size do
    if j ≥ b.size then out := out.push a[i]!; i := i + 1
    else if i ≥ a.size then out := out.push b[j]!; j := j + 1
    else if Item.lt a[i]! b[j]! then out := out.push a[i]!; i := i + 1
    else if Item.lt b[j]! a[i]! then out := out.push b[j]!; j := j + 1
    else out := out.push a[i]!; i := i + 1; j := j + 1
  return out

/-- The sets of `Item`s met so far, interned: almost every constant reaches the same few
thousand axioms (Goose's untranslated types among them), so the distinct sets are few
and a union of two of them is computed once. -/
structure Interned where
  sets : Array (Array Item) := #[#[]]
  ids : Std.HashMap (Array Item) Nat := ({} : Std.HashMap (Array Item) Nat).insert #[] 0
  unions : Std.HashMap (Nat × Nat) Nat := {}

def Interned.intern (t : Interned) (s : Array Item) : Interned × Nat :=
  match t.ids.get? s with
  | some i => (t, i)
  | none => ({ t with sets := t.sets.push s, ids := t.ids.insert s t.sets.size }, t.sets.size)

def Interned.union (t : Interned) (a b : Nat) : Interned × Nat :=
  if a == b || b == 0 then (t, a) else if a == 0 then (t, b) else
  let k := if a < b then (a, b) else (b, a)
  match t.unions.get? k with
  | some u => (t, u)
  | none =>
    let (t, u) := t.intern (mergeItems t.sets[a]! t.sets[b]!)
    ({ t with unions := t.unions.insert k u }, u)

/-! **Steps into Perennial's model of `fmt.Errorf`** (the term-level errorf gate, 2026-11-18,
replacing a text search). Perennial's model of `fmt.Errorf` is `errors.New(format)` (`%w` and the
arguments' formatting methods not modelled). A proof that steps into it (`wp_start`/`wp_apply` on a
call of `@! fmt.Errorf`, or a hand-written `func_unfold`) needs `#(functions "fmt.Errorf" []) =
fmt.Errorf.impl`, which only the `FuncUnfold` instance `fmt.Assumptions.Errorf_unfold` (a field of
the class `fmt.Assumptions`) gives: `functions` is uninterpreted otherwise. So its proof term
mentions one of `errorfAtoms` (the field's projection; the model's body `fmt.Errorf.impl`, which
the instance's type names; the class's recursors), or a raw `Expr.proj` of the class at the
field's index. Such a constant is an errorf step unless it is the class's own (declared in
Perennial's generated `fmt` module) or sanctioned
(Perennial's `fmt.Errorf.wp_proof`: its post is some `Error()` string, its premise `ArgsWf`, no
argument an error or with methods, so its statement is true of Go; and `fmt.Errorf.wp_proof_bytes`
(`fmt.Errorf.spec_bytes`, `wp_proof`'s generalization with the contents of `[]byte`/`[]string`
arguments lent; `wp_proof` is its instance with nothing lent): same post `errorfErr`, message by
`SprintfOutB`, premise `argsOkB`; true of Go; coordinator-E #94 7857972676); a sanctioned constant's steps
are not propagated. `etc/errorf-wrap-check.py` fails on a step outside its reviewed modules. -/

def errorfCls : Name := `Perennial.fmt.Assumptions
def errorfField : Name := `Perennial.fmt.Assumptions.Errorf_unfold
def errorfImpl : Name := `Perennial.fmt.Errorf.impl
def errorfRec : Name := errorfCls ++ `rec
def errorfCasesOn : Name := errorfCls ++ `casesOn
def errorfRecOn : Name := errorfCls ++ `recOn
def errorfSanctionedNames : List Name :=
  [`Perennial.fmt.Errorf.wp_proof, `Perennial.fmt.Errorf.wp_proof_bytes]

@[inline] def isErrorfAtom (c : Name) : Bool :=
  c == errorfField || c == errorfImpl || c == errorfRec || c == errorfCasesOn || c == errorfRecOn

@[inline] def isErrorfSanctioned (n : Name) : Bool :=
  errorfSanctionedNames.contains n

/-- The field's index among the class's fields (for a raw `Expr.proj`; none without the class:
`etc/tcb-report.py --selftest`'s environment). -/
def errorfFieldIdx (env : Environment) : Option Nat :=
  if isStructure env errorfCls then (getStructureFields env errorfCls).idxOf? `Errorf_unfold
  else none

/-- The class's own constants (its projections, constructor, recursors), declared with it in
Perennial's generated `fmt` module: only those are exempt, not anything named under it elsewhere. -/
@[inline] def isErrorfClsOwn (env : Environment) (clsModIdx : Option ModuleIdx) (n : Name) : Bool :=
  errorfCls.isPrefixOf n &&
    match clsModIdx, env.getModuleIdxFor? n with
    | some ci, some ni => ni == ci
    | _, _ => false

def errorfRawProj (idx : Option Nat) (ci : ConstantInfo) : Bool :=
  match idx with
  | none => false
  | some i => (ciExprs ci).any fun e =>
      (e.find? fun e => match e with
        | .proj s j _ => s == errorfCls && j == i
        | _ => false).isSome

-- NATIVE_EXTERN_BEGIN (replaced with @[extern] bindings by etc/proof_roots.py:lean_script
-- when compiled natively with etc/tcb-report-walk.c; pure Lean fallback for `lean --run`)
def cCollectConst (type : @& Expr) (val? : @& Option Expr)
    (checkProj : Bool) (clsName : @& Name) (projIdx : @& Nat) :
    Array Name × Bool × Nat := Id.run do
  let (ds, valCount) := match val? with
    | some v =>
      let vs := v.getUsedConstants
      let ts := type.getUsedConstants
      (vs ++ ts, vs.size)
    | none => (type.getUsedConstants, 0)
  let hasRawProj := if !checkProj then false else
    if !ds.contains clsName then false else
      let check (e : Expr) := (e.find? fun e => match e with
        | .proj s j _ => j == projIdx && s == clsName
        | _ => false).isSome
      check type || match val? with | some v => check v | none => false
  return (ds, hasRawProj, valCount)

@[inline] def cExprUsedConsts (e : @& Expr) : Array Name := e.getUsedConstants
-- NATIVE_EXTERN_END

@[inline] def exprUsedConsts (e : Expr) : Array Name := cExprUsedConsts e

/-- Collect the constants used by `ci` (`type` and `value?`, proofs included), while detecting
`sorryAx`, `errorfAtoms`, raw `Expr.proj` on `errorfCls` at `idx`, and (when `collectUses` is
true) root theorems referenced by `ci.value?` (reusing the first `valCount` entries of `ds`). -/
def collectConst (ci : ConstantInfo) (idx : Option Nat)
    (collectUses : Bool) (selfName : Name) (rootSet : Std.HashSet Name) :
    Array Name × Bool × Bool × Bool × Array Name := Id.run do
  let val? := ci.value? (allowOpaque := true)
  let (checkProj, projIdx) := match idx with
    | some i => (true, i)
    | none => (false, 0)
  let (ds0, hasRawProj, valCount) := cCollectConst ci.type val? checkProj errorfCls projIdx
  let ds := if val?.isSome then ds0 else
    match ci with
    | .inductInfo val => ds0 ++ val.ctors.toArray
    | .ctorInfo val => ds0.push val.name
    | .recInfo val => ds0 ++ val.all.toArray
    | _ => ds0
  let mut uses : Array Name := #[]
  if collectUses && valCount > 0 then
    for i in [0:valCount] do
      let c := ds[i]!
      if c != selfName && rootSet.contains c then
        uses := uses.push c
  let mut hasSorry : Bool := false
  let mut hasErrorfAtom : Bool := false
  for c in ds do
    if c == ``sorryAx then hasSorry := true
    if isErrorfAtom c then hasErrorfAtom := true
  return (ds, hasSorry, hasErrorfAtom, hasRawProj, uses)

/-- Bit flags computed in parallel for each constant walked by `usedConstants`:
bit 0 = axiom, bit 1 = sorry, bit 2 = errorf step, bit 3 = `--require` match,
bit 4 = sanctioned errorf, bit 5 = present in `env`. -/
structure UsedGraph where
  idToName : Array Name
  adj : Array (Array Nat)
  flags : Array UInt8
  rootUses : Array (Array Name)

/-- The constants each constant reachable from `roots` uses (its type and its value, proofs
included), computed level by level in parallel tasks with dense integer node IDs for fast DFS
in `closure`. -/
def usedConstants (env : Environment) (roots : Array Name) (reqs : List Name)
    (rootSet : Std.HashSet Name) : IO UsedGraph := do
  let idx := errorfFieldIdx env
  let clsModIdx := env.getModuleIdxFor? errorfCls
  let nRoots := roots.size
  let initCap := max 1024 (nRoots * 16)
  let mut nameToId : Std.HashMap Name Nat := Std.HashMap.emptyWithCapacity initCap
  let mut idToName : Array Name := Array.mkEmpty initCap
  let mut adj : Array (Array Nat) := Array.mkEmpty initCap
  let mut flags : Array UInt8 := Array.mkEmpty initCap
  let mut frontier : Array (Nat × Name) := Array.mkEmpty nRoots
  for r in roots do
    if !nameToId.contains r then
      let id := idToName.size
      nameToId := nameToId.insert r id
      idToName := idToName.push r
      adj := adj.push #[]
      flags := flags.push 0
      frontier := frontier.push (id, r)
  let mut rootUses : Array (Array Name) := Array.replicate nRoots #[]
  while frontier.size > 0 do
    let chunk := max 16 (frontier.size / 128)
    let mut tasks : Array (Task (Array (Nat × Array Name × UInt8 × Array Name))) := #[]
    let mut i := 0
    while i < frontier.size do
      let part := frontier.extract i (i + chunk)
      tasks := tasks.push <| Task.spawn fun _ => part.map fun (id, n) =>
        match env.find? n (skipRealize := true) with
        | none => (id, #[], (0 : UInt8), #[])
        | some ci =>
          let (ds, hasSorry, hasErrorfAtom, hasRawProj, uses) :=
            collectConst ci idx (id < nRoots) n rootSet
          let isAx := match ci with | .axiomInfo _ => true | _ => false
          let isSanc := isErrorfSanctioned n
          let isEf := !isErrorfAtom n && !isSanc && !isErrorfClsOwn env clsModIdx n &&
            (hasErrorfAtom || hasRawProj)
          let isReq := matchesAny reqs n
          let fl : UInt8 :=
            32 |||
            (if isAx then 1 else 0) |||
            (if hasSorry then 2 else 0) |||
            (if isEf then 4 else 0) |||
            (if isReq then 8 else 0) |||
            (if isSanc then 16 else 0)
          (id, ds, fl, uses)
      i := i + chunk
    let mut next : Array (Nat × Name) := #[]
    for t in tasks do
      for (id, ds, fl, uses) in t.get do
        flags := flags.set! id fl
        if id < nRoots then
          rootUses := rootUses.set! id uses
        let mut dIds : Array Nat := Array.mkEmpty ds.size
        for d in ds do
          match nameToId.get? d with
          | some did => dIds := dIds.push did
          | none =>
            let did := idToName.size
            nameToId := nameToId.insert d did
            idToName := idToName.push d
            adj := adj.push #[]
            flags := flags.push 0
            next := next.push (did, d)
            dIds := dIds.push did
        adj := adj.set! id dIds
    frontier := next
  return { idToName, adj, flags, rootUses }

/-- Memoized transitive closure of `Item`s over the dense integer graph using iterative Tarjan's
SCC algorithm so that cycles in the constant graph (e.g. an inductive type and its constructors)
assign every member of an SCC the component's full union of items, independent of DFS visit
order. Returns the interned table, each root's interned trust-base id (aligned with `roots`),
and each root's `uses`. -/
partial def closure (env : Environment) (roots : Array Name) (reqs : List Name := [])
    (rootSet : Std.HashSet Name := {}) :
    IO (Interned × Array Nat × Array (Array Name) × UsedGraph) := do
  let t0 ← IO.monoMsNow
  let g ← usedConstants env roots reqs rootSet
  let nNodes := g.idToName.size
  IO.eprintln s!"tcb: walked {nNodes} constants in {(← IO.monoMsNow) - t0} ms"
  let mut index : Array Nat := Array.replicate nNodes 0
  let mut lowlink : Array Nat := Array.replicate nNodes 0
  let mut onTarjan : Array Bool := Array.replicate nNodes false
  let mut sccStack : Array Nat := #[]
  let mut memo : Array Nat := Array.replicate nNodes 0
  let mut nextIdx : Nat := 1
  let mut t : Interned := {}
  let mut callStack : Array (Nat × Nat) := #[]
  for ri in [0:roots.size] do
    if index[ri]! != 0 then continue
    index := index.set! ri nextIdx
    lowlink := lowlink.set! ri nextIdx
    nextIdx := nextIdx + 1
    sccStack := sccStack.push ri
    onTarjan := onTarjan.set! ri true
    callStack := callStack.push (ri, 0)
    while callStack.size > 0 do
      let (u, pos) := callStack.back!
      let deps := g.adj[u]!
      if pos < deps.size then
        callStack := callStack.set! (callStack.size - 1) (u, pos + 1)
        let d := deps[pos]!
        if index[d]! == 0 then
          index := index.set! d nextIdx
          lowlink := lowlink.set! d nextIdx
          nextIdx := nextIdx + 1
          sccStack := sccStack.push d
          onTarjan := onTarjan.set! d true
          callStack := callStack.push (d, 0)
        else if onTarjan[d]! then
          let id := index[d]!
          if id < lowlink[u]! then
            lowlink := lowlink.set! u id
      else
        callStack := callStack.pop
        if callStack.size > 0 then
          let p := callStack.back!.1
          let lu := lowlink[u]!
          if lu < lowlink[p]! then
            lowlink := lowlink.set! p lu
        if lowlink[u]! == index[u]! then
          -- Pop the entire SCC rooted at `u`.
          let mut comp : Array Nat := #[]
          let mut popping := true
          while popping do
            let v := sccStack.back!
            sccStack := sccStack.pop
            onTarjan := onTarjan.set! v false
            comp := comp.push v
            if v == u then popping := false
          -- Union every member's direct items and every already-finalized outgoing SCC's items
          -- (members of `comp` still have `memo[v] == 0`, which is the identity of `t.union`).
          let mut acc : Nat := 0
          for v in comp do
            let fl := g.flags[v]!
            if (fl &&& 15) != 0 then
              let n := g.idToName[v]!
              let mut own : Array Item := #[]
              if (fl &&& 1) != 0 then own := own.push (.ax n)
              if (fl &&& 2) != 0 then own := own.push (.sorry n)
              if (fl &&& 4) != 0 then own := own.push (.errorf n)
              if (fl &&& 8) != 0 then own := own.push (.req n)
              let (t', i0) := t.intern own
              t := t'
              let (t', merged) := t.union acc i0
              t := t'
              acc := merged
            for d in g.adj[v]! do
              let dm := memo[d]!
              if dm != 0 && dm != acc then
                let (t', merged) := t.union acc dm
                t := t'
                acc := merged
          for v in comp do
            if (g.flags[v]! &&& 16) != 0 then
              let (t', filtered) := t.intern (t.sets[acc]!.filter (·.tag != 2))
              t := t'
              memo := memo.set! v filtered
            else
              memo := memo.set! v acc
  IO.eprintln s!"tcb: {t.sets.size} distinct trust bases, {t.unions.size} unions"
  let rootIds := Array.ofFn (n := roots.size) fun i => memo[i.val]!
  return (t, rootIds, g.rootUses, g)

/-- Whether `n` is declared in this repository's specs and proofs: `Spec.*`, `Proof.*`,
and `ROOT.Spec.*`, `ROOT.Proof.*` for the part roots `parts`. -/
def isProject (parts : List Name) (mn : Array Name) (env : Environment) (n : Name) : Bool :=
  let m := modOf mn env n
  let r := m.getRoot
  r == `Spec || r == `Proof ||
    parts.any fun p => (p ++ `Spec).isPrefixOf m || (p ++ `Proof).isPrefixOf m

/-- Whether the scripts counting the verified code read a theorem's name as a Go function's proof:
its last component is `wp_proof` or a variant of it, or a package's `wp_initialize'`. -/
def isCountedName : Name → Bool
  | .str _ s => s.startsWith "wp_proof" || s.startsWith "wp_initialize'"
  | _ => false

/-- The theorems of this repository's specs and proofs that step into a Go function's body (their
term uses `X.impl`; a hand-written model's, in `TrustedCode`, is not a body) and do not belong to a
counted name's declaration: the constant, the bodies, and whether a root reaches it without passing
a counted name. The scripts that count the verified code go from a top-level theorem to the counted
names, so a body stepped into by an exposed theorem is counted for no function
(`etc/proof-names-check.py`). -/
def bodySteps (parts : List Name) (mn : Array Name) (env : Environment) (nRoots : Nat)
    (g : UsedGraph) : Array (Name × Array Name × Bool) := Id.run do
  let n := g.idToName.size
  let isBody := g.idToName.map fun
    | c@(.str _ "impl") => !(`Perennial.pkg_id).isPrefixOf c &&
        !(modOf mn env c).components.contains `TrustedCode
    | _ => false
  let counted := g.idToName.map isCountedName
  let mut exposed : Array Bool := Array.replicate n false
  let mut todo : Array Nat := #[]
  for r in [0:nRoots] do
    if !counted[r]! then
      exposed := exposed.set! r true
      todo := todo.push r
  while todo.size > 0 do
    let m := todo.back!
    todo := todo.pop
    for d in g.adj[m]! do
      if !exposed[d]! && !counted[d]! then
        exposed := exposed.set! d true
        todo := todo.push d
  let mut out : Array (Name × Array Name × Bool) := #[]
  for m in [0:n] do
    if counted[m]! then continue
    let is := g.adj[m]!.filter (isBody[·]!)
    if is.isEmpty then continue
    let c := g.idToName[m]!
    if !isProject parts mn env c then continue
    unless env.find? c (skipRealize := true) matches some (.thmInfo _) do continue
    if isCountedName (rootOf env c).1 then continue
    out := out.push (c, is.map (g.idToName[·]!), exposed[m]!)
  return out

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

/-- A constant's meaning as a hash: its kind, universe parameters, type, and body if it is a
definition; an inductive's constructors. Lean's structural `Expr.hash`: binder names and binder
info are not part of it, binders' types are (a section `variable` an axiom takes, an instance
argument). The same function as `.claude/skills/proof-perf/fingerprint.lean`'s `meaningHash`
(the statement fingerprint of the perf runs), copied since neither script can import the other;
`etc/tcb-report.py --selftest` checks that the two agree. An axiom's is its `fp`. -/
def meaningHash (ci : ConstantInfo) : UInt64 :=
  let h := mixHash (hash (kindOf ci)) (mixHash (hash ci.levelParams) ci.type.hash)
  match ci with
  | .defnInfo d => mixHash h d.value.hash
  | .opaqueInfo d => mixHash h d.value.hash
  | .inductInfo d => mixHash h (hash d.ctors)
  | _ => h

/-- The constants a constant's meaning is made of: its type, and its body if it is a
definition (not a proof); an inductive's constructors. -/
def meaningDepsArr (ci : ConstantInfo) : Array Name := Id.run do
  let mut s : Std.HashSet Name := {}
  let mut out : Array Name := #[]
  for c in exprUsedConsts ci.type do
    if !s.contains c then s := s.insert c; out := out.push c
  match ci with
  | .defnInfo d =>
    for c in exprUsedConsts d.value do
      if !s.contains c then s := s.insert c; out := out.push c
  | .opaqueInfo d =>
    for c in exprUsedConsts d.value do
      if !s.contains c then s := s.insert c; out := out.push c
  | .inductInfo d =>
    for c in d.ctors do
      if !s.contains c then s := s.insert c; out := out.push c
  | .ctorInfo d =>
    if !s.contains d.induct then out := out.push d.induct
  | _ => pure ()
  return out

/-- `statementDefs`' view of a constant, shared by all roots: `none` if the walk does not
enter it (outside this repository, a theorem, unknown), else the constants of its
meaning (`meaningDepsArr`) and the declaration it belongs to (`rootOf`). -/
abbrev DefCache := Std.HashMap Name (Option (Array Name × Name))

/-- `statementDefs parts env ci.type` for each root `ci`, given each root's precomputed
statement constants `stmts`. Each constant's entry is computed once, level by level, in parallel
tasks; then each root's walk, over those entries only, in parallel tasks too, returning each
root's definitions sorted by `Name.quickLt`. -/
def statementClosures (parts : List Name) (mn : Array Name) (env : Environment)
    (stmts : Array (Array Name)) : IO (Array (Array Name)) := do
  let entry (n : Name) : Option (Array Name × Name) :=
    if !isProject parts mn env n then none else
      match env.find? n (skipRealize := true) with
      | none | some (.thmInfo _) => none
      | some ci => some (meaningDepsArr ci, (rootOf env n (user := false)).1)
  let mut cache : DefCache := {}
  let mut seen : Std.HashSet Name := {}
  let mut frontier : Array Name := #[]
  for st in stmts do
    for n in st do
      if !seen.contains n then seen := seen.insert n; frontier := frontier.push n
  while frontier.size > 0 do
    let chunk := max 64 (frontier.size / 256)
    let mut tasks : Array (Task (Array (Name × Option (Array Name × Name)))) := #[]
    let mut i := 0
    while i < frontier.size do
      let part := frontier.extract i (i + chunk)
      tasks := tasks.push <| Task.spawn fun _ => part.map fun n => (n, entry n)
      i := i + chunk
    let mut next : Array Name := #[]
    for t in tasks do
      for (n, e) in t.get do
        cache := cache.insert n e
        if let some (deps, _) := e then
          for d in deps do
            if !seen.contains d then seen := seen.insert d; next := next.push d
    frontier := next
  let tbl := cache
  let chunk := max 8 (stmts.size / 256)
  let mut tasks : Array (Task (Array (Array Name))) := #[]
  let mut i := 0
  while i < stmts.size do
    let part := stmts.extract i (i + chunk)
    tasks := tasks.push <| Task.spawn fun _ => part.map fun st => Id.run do
      let mut seen : Std.HashSet Name := {}
      let mut outSet : Std.HashSet Name := {}
      let mut out : Array Name := #[]
      let mut todo : Array Name := st
      while todo.size > 0 do
        let n := todo.back!
        todo := todo.pop
        if seen.contains n then continue
        seen := seen.insert n
        let some (some (deps, r)) := tbl.get? n | continue
        if !outSet.contains r then
          outSet := outSet.insert r
          out := out.push r
        for d in deps do
          if !seen.contains d then todo := todo.push d
      return out.qsort Name.quickLt
    i := i + chunk
  let mut out : Array (Array Name) := Array.mkEmpty stmts.size
  for t in tasks do
    for sd in t.get do
      out := out.push sd
  return out

/-! **Trusted `opaque` constants.** An `opaque` is not an axiom (`#print axioms` does not list
it), but a statement written in terms of one, or an axiom about one, is only as meaningful as what
the reader takes the constant to be: it is trusted as a definition is. `opaqueClosure` finds, for
the roots' statements and the axioms, the `opaque` constants (the kernel's: `opaque` and
`partial def`) their meaning reaches: through the types of the constants, the bodies of
definitions (not of theorems, nor an `opaque`'s value, which the kernel does not unfold) and an
inductive type's constructors, entering only this repository's modules (`--local=ROOT`: Lean,
Std, Mathlib, Iris and Perennial are trusted as a whole, as their axioms are), the Goose
translations included (they reach the trusted models). Counted: the `opaque`s declared in this
repository's modules except its Goose translations (`isTranslation`), whatever their namespace
(`TrustedCode/`'s are in `Perennial.<pkg>`): the translations' (an untranslated type's
`T.underlying`, `T.zero_val`, an untranslated constant) are Goose's output, trusted with the
translator as Perennial's own generated declarations are. -/

/-- Whether module `m` is one of this repository's (its root a `--local=ROOT`). -/
def isLocalMod (locals : List Name) (m : Name) : Bool :=
  !m.isAnonymous && locals.contains m.getRoot

/-- Whether module `m` is a Goose translation of this repository: `Code.*`,
`GeneratedProof.*`, or a part root's `ROOT.Code.*`, `ROOT.GeneratedProof.*`. -/
def isTranslation (parts : List Name) (m : Name) : Bool :=
  let gen (p : Name) := (p ++ `Code).isPrefixOf m || (p ++ `GeneratedProof).isPrefixOf m
  gen .anonymous || parts.any gen

/-- The constants a constant's meaning is made of, for `opaqueClosure`: its type; a
definition's body; an `opaque`'s type only; a theorem's nothing (not entered); an inductive
type's constructors' types, with the other types of its mutual block's (theirs, without the
block's own names: no cycle through a block). -/
def opaqueDeps (env : Environment) (ci : ConstantInfo) : Array Name :=
  match ci with
  | .thmInfo _ => #[]
  | .opaqueInfo _ => exprUsedConsts ci.type
  | .inductInfo d => Id.run do
    let mut s : Std.HashSet Name := {}
    for j in d.all do s := s.insert j
    let mut out : Array Name := #[]
    for j in d.all do
      if let some (.inductInfo dj) := env.find? j (skipRealize := true) then
        for c in exprUsedConsts dj.type do
          if !s.contains c then s := s.insert c; out := out.push c
        for ctor in dj.ctors do
          if let some cc := env.find? ctor (skipRealize := true) then
            for c in exprUsedConsts cc.type do
              if !s.contains c then s := s.insert c; out := out.push c
    return out
  | _ => meaningDepsArr ci

/-- The trusted `opaque` constants (see above) the meaning of each constant reachable from
`starts` reaches, as ids of interned sets of `.opq` items (memoized, iterative DFS as in
`closure`; a constant on a cycle sees the partial result). The constants' `opaqueDeps` are
computed first, level by level, in parallel tasks, as in `usedConstants`. -/
partial def opaqueClosure (locals parts : List Name) (mn : Array Name) (env : Environment)
    (starts : Array Name) (mentions : List Name := []) :
    IO (Interned × Std.HashMap Name Nat × Std.HashMap Name (Array Name)) := do
  let isLocal (n : Name) := isLocalMod locals (modOf mn env n)
  let mut deps : Std.HashMap Name (Array Name) := {}
  let mut seen : Std.HashSet Name := starts.foldl (·.insert ·) {}
  let mut frontier : Array Name := starts
  while frontier.size > 0 do
    let chunk := max 64 (frontier.size / 256)
    let mut tasks : Array (Task (Array (Name × Array Name))) := #[]
    let mut i := 0
    while i < frontier.size do
      let part := frontier.extract i (i + chunk)
      tasks := tasks.push <| Task.spawn fun _ => part.map fun n =>
        (n, if !isLocal n then #[] else match env.find? n (skipRealize := true) with
          | some ci => opaqueDeps env ci
          | none => #[])
      i := i + chunk
    let mut next : Array Name := #[]
    for t in tasks do
      for (n, ds) in t.get do
        deps := deps.insert n ds
        for d in ds do
          if !seen.contains d then
            seen := seen.insert d
            next := next.push d
    frontier := next
  let mut memo : Std.HashMap Name Nat := {}
  let mut onStack : Std.HashSet Name := {}
  let mut t : Interned := {}
  for r in starts do
    if memo.contains r then continue
    let mut stack : Array (Name × Bool) := #[(r, false)]
    while stack.size > 0 do
      let (n, expanded) := stack.back!
      if memo.contains n then
        stack := stack.pop; continue
      let ds := deps.getD n #[]
      if !expanded then
        stack := stack.set! (stack.size - 1) (n, true)
        onStack := onStack.insert n
        for d in ds do
          if !memo.contains d && !onStack.contains d then
            stack := stack.push (d, false)
      else
        let m := modOf mn env n
        let own : Array Item := match env.find? n (skipRealize := true) with
          | some (.opaqueInfo _) =>
            if isLocalMod locals m && !isTranslation parts m then #[.opq n] else #[]
          | _ => #[]
        let own := if matchesAny mentions n then own.push (.mention n) else own
        let mut acc : Nat := 0
        if !own.isEmpty then
          let (t', i0) := t.intern own
          t := t'
          acc := i0
        for d in ds do
          let dm := memo.getD d 0
          if dm != 0 && dm != acc then
            let (t', u) := t.union acc dm
            t := t'
            acc := u
        memo := memo.insert n acc
        onStack := onStack.erase n
        stack := stack.pop
  return (t, memo, deps)

/-! **Deep fingerprints.** An axiom's `fp` (`meaningHash` of its type) does not change when a
definition its statement is written in terms of changes, though what the axiom says does. Its
`dfp` does: a hash of the set of this repository's constants its meaning reaches, under
`opaqueClosure`'s rule (types, definitions' bodies, an inductive type's constructors and mutual
block; not proofs; only this repository's modules, `--local=ROOT`, the Goose translations
included), the axiom itself among them. Each constant contributes its name and `nodeHash`; the
pairs are sorted before they are combined, so the hash does not depend on the order of the walk. -/

/-- A constant's part of a deep fingerprint: its `meaningHash`, and an inductive type's whole
mutual block's with their constructors' (whose types `meaningHash` does not cover). -/
def nodeHash (env : Environment) (ci : ConstantInfo) : UInt64 :=
  match ci with
  | .inductInfo d => d.all.foldl (init := meaningHash ci) fun h j =>
      match env.find? j with
      | some cj@(.inductInfo dj) =>
        dj.ctors.foldl (init := mixHash h (meaningHash cj)) fun h c =>
          match env.find? c with | some cc => mixHash h (meaningHash cc) | none => h
      | _ => h
  | _ => meaningHash ci

/-- The deep fingerprints (`dfp`) of `axs`, from `opaqueClosure`'s `deps`; and the nodes (this
repository's constants some axiom's meaning reaches) with their `nodeHash`, for the `dh` lines.
Each node's hash is computed once, in parallel tasks; each axiom's walk, over them, too. -/
def deepFingerprints (isLocal : Name → Bool) (env : Environment)
    (deps : Std.HashMap Name (Array Name)) (axs : Array Name) :
    IO (Std.HashMap Name UInt64 × Array Name × Std.HashMap Name UInt64) := do
  let isNode (n : Name) := isLocal n && (env.find? n (skipRealize := true)).isSome
  -- the nodes: every local constant some axiom reaches
  let mut seen : Std.HashSet Name := {}
  let mut nodes : Array Name := #[]
  let mut todo : Array Name := axs
  while todo.size > 0 do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if !isNode n then continue
    nodes := nodes.push n
    for d in deps.getD n #[] do
      if !seen.contains d then todo := todo.push d
  let chunk := max 64 (nodes.size / 256)
  let mut tasks : Array (Task (Array (Name × UInt64))) := #[]
  let mut i := 0
  while i < nodes.size do
    let part := nodes.extract i (i + chunk)
    tasks := tasks.push <| Task.spawn fun _ => part.map fun n =>
      (n, match env.find? n (skipRealize := true) with | some ci => nodeHash env ci | none => 0)
    i := i + chunk
  let mut nh : Std.HashMap Name UInt64 := {}
  for t in tasks do
    for (n, h) in t.get do nh := nh.insert n h
  let tbl := nh
  -- an axiom's walk: itself (even if not a node: Lean's, Perennial's) and the nodes it reaches
  let one (a : Name) : UInt64 := Id.run do
    let mut seen : Std.HashSet Name := {}
    let mut pairs : Array (UInt64 × UInt64) := #[]
    let mut todo : Array Name := #[a]
    let own := match env.find? a (skipRealize := true) with | some ci => nodeHash env ci | none => 0
    while todo.size > 0 do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      if n == a then pairs := pairs.push (hash n, own)
      else match tbl.get? n with
        | some h => pairs := pairs.push (hash n, h)
        | none => continue
      for d in deps.getD n #[] do
        if !seen.contains d then todo := todo.push d
    let sorted := pairs.qsort fun x y => x.1 < y.1 || (x.1 == y.1 && x.2 < y.2)
    return sorted.foldl (init := (7 : UInt64)) fun h (x, y) => mixHash h (mixHash x y)
  let chunk := max 4 (axs.size / 256)
  let mut axTasks : Array (Task (Array (Name × UInt64))) := #[]
  i := 0
  while i < axs.size do
    let part := axs.extract i (i + chunk)
    axTasks := axTasks.push <| Task.spawn fun _ => part.map fun a => (a, one a)
    i := i + chunk
  let mut out : Std.HashMap Name UInt64 := {}
  for t in axTasks do
    for (a, h) in t.get do out := out.insert a h
  return (out, nodes, nh)

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let parts : List Name := args.filterMap fun a =>
    (a.dropPrefix? "--part=").map (·.toString.toName)
  let locals : List Name := args.filterMap fun a =>
    (a.dropPrefix? "--local=").map (·.toString.toName)
  let reqs : List Name := args.filterMap fun a =>
    (a.dropPrefix? "--require=").map (·.toString.toName)
  let mentions : List Name := args.filterMap fun a =>
    (a.dropPrefix? "--mention=").map (·.toString.toName)
  let mods : Array Name :=
    (args.filter (!·.startsWith "--")).toArray.map String.toName
  if mods.isEmpty then
    IO.eprintln "usage: etc/tcb-report.lean [--part=ROOT]... [--local=ROOT]... MODULE..."
    return 2
  let env ← importModules (mods.map fun m => { module := m }) {} (leakEnv := true)
  -- the given modules' own theorems, from their module data (walking every constant of the
  -- environment took most of a run's time outside the closure); a constant listed in a
  -- module's data but attributed to another (a `congr_simp` lemma realized in both) is the
  -- other's
  let mut roots : Array Name := #[]
  let mn := env.header.moduleNames
  for i in [0:mn.size] do
    let m := mn[i]!
    if mods.contains m then
      for n in env.header.moduleData[i]!.constNames do
        if let some ci := env.find? n (skipRealize := true) then
          if ci matches .thmInfo _ && !n.isInternalDetail && modOf mn env n == m then
            roots := roots.push n
  roots := roots.qsort (·.toString < ·.toString)
  IO.eprintln s!"tcb: {roots.size} root theorems in {mods.toList}"
  let rootSet : Std.HashSet Name := roots.foldl (init := Std.HashSet.emptyWithCapacity roots.size) (·.insert ·)
  let t1 ← IO.monoMsNow
  let (clT, rootClIds, rootUses, graph) ← closure env roots reqs rootSet
  IO.eprintln s!"tcb: closure in {(← IO.monoMsNow) - t1} ms"
  -- precompute each root's statement constants once (reused for opaques, statementClosures, and output)
  let t3 ← IO.monoMsNow
  let rootStmts : Array (Array Name) := Id.run do
    let chunk := max 32 (roots.size / 64)
    let mut tasks : Array (Task (Array (Array Name))) := #[]
    let mut i := 0
    while i < roots.size do
      let part := roots.extract i (i + chunk)
      tasks := tasks.push <| Task.spawn fun _ => part.map fun r =>
        match env.find? r (skipRealize := true) with
        | some ci => exprUsedConsts ci.type
        | none => #[]
      i := i + chunk
    let mut out : Array (Array Name) := Array.mkEmpty roots.size
    for t in tasks do
      for st in t.get do out := out.push st
    return out
  -- the trusted `opaque`s of the roots' statements and of the axioms they depend on
  let mut starts : Array Name := #[]
  let mut startSeen : Std.HashSet Name := {}
  let mut seenClSets : Array Bool := Array.replicate clT.sets.size false
  for ri in [0:roots.size] do
    for n in rootStmts[ri]! do
      if !startSeen.contains n then startSeen := startSeen.insert n; starts := starts.push n
    let cid := rootClIds[ri]!
    if !seenClSets[cid]! then
      seenClSets := seenClSets.set! cid true
      for it in clT.sets[cid]! do
        if let .ax a := it then
          if !startSeen.contains a then startSeen := startSeen.insert a; starts := starts.push a
  let (opqT, opqMemo, opqDeps) ← opaqueClosure locals parts mn env starts mentions
  IO.eprintln s!"tcb: opaques of {starts.size} statement constants and axioms in {(← IO.monoMsNow) - t3} ms"
  -- the axioms' deep fingerprints
  let t4 ← IO.monoMsNow
  let allAx : Array Name := Id.run do
    let mut s : Std.HashSet Name := {}
    let mut out : Array Name := #[]
    let mut seenC : Array Bool := Array.replicate clT.sets.size false
    for ri in [0:roots.size] do
      let cid := rootClIds[ri]!
      if !seenC[cid]! then
        seenC := seenC.set! cid true
        for it in clT.sets[cid]! do
          if let .ax a := it then
            if !s.contains a then s := s.insert a; out := out.push a
    return out
  let (dfps, dnodes, dnh) ←
    deepFingerprints (fun n => isLocalMod locals (modOf mn env n)) env opqDeps allAx
  IO.eprintln s!"tcb: deep fingerprints of {allAx.size} axioms over {dnodes.size} constants in {(← IO.monoMsNow) - t4} ms"
  let t2 ← IO.monoMsNow
  let out ← IO.getStdout
  out.putStrLn "{\"t\":\"group\"}"
  -- the axioms and definitions, numbered in the order first met
  let mut axIdx : Std.HashMap Name Nat := {}
  let mut axList : Array Name := #[]
  let mut defIdx : Std.HashMap Name Nat := {}
  let mut defList : Array Name := #[]
  let mut opqIdx : Std.HashMap Name Nat := {}
  let mut opqList : Array Name := #[]
  let mut opqT := opqT
  let mut sorries : Std.HashMap Name (Name × Nat × Bool) := {}
  let mut errorfs : NameSet := {}
  -- precompute each distinct trust base's combined axiom-opaques id once
  let mut axOpqOf : Array (Option Nat) := Array.replicate clT.sets.size none
  -- the statements' definitions (`statementDefs`' result for every root), each constant's
  -- closure computed once and shared by the roots (`statementClosures`: one walk per root, 35
  -- of the largest run's seconds, 2026-11-18)
  let sdOf ← statementClosures parts mn env rootStmts
  -- whether a constant's `sorry` is synthetic, once per constant (it walks the whole term)
  let mut synthOf : Std.HashMap Name Bool := {}
  for ri in [0:roots.size] do
    let r := roots[ri]!
    let cid := rootClIds[ri]!
    let items := clT.sets[cid]!
    let mut axs : Array String := #[]
    let mut srs : Array String := #[]
    let mut efs : Array String := #[]
    let mut rqs : Array String := #[]
    -- its statement's and its axioms' trusted `opaque`s
    let mut oid : Nat := 0
    for n in rootStmts[ri]! do
      let dm := opqMemo.getD n 0
      if dm != 0 && dm != oid then
        let (t', u) := opqT.union oid dm
        opqT := t'; oid := u
    let axOid ← match axOpqOf[cid]! with
      | some v => pure v
      | none =>
        let mut v : Nat := 0
        for it in items do
          if let .ax a := it then
            let dm := opqMemo.getD a 0
            if dm != 0 && dm != v then
              let (t', u) := opqT.union v dm
              opqT := t'; v := u
        axOpqOf := axOpqOf.set! cid (some v)
        pure v
    if axOid != 0 && axOid != oid then
      let (t', u) := opqT.union oid axOid
      opqT := t'; oid := u
    for it in items do
      match it with
      | .ax a =>
        let k ← match axIdx.get? a with
          | some k => pure k
          | none =>
            axIdx := axIdx.insert a axList.size; axList := axList.push a; pure (axList.size - 1)
        axs := axs.push (toString k)
      | .errorf c => errorfs := errorfs.insert c; efs := efs.push c.toString
      | .sorry s =>
        let (u, line) := rootOf env s
        let synth ← match synthOf.get? s with
          | some b => pure b
          | none =>
            let b := match env.find? s (skipRealize := true) with
              | some ci => (ciExprs ci).any hasSyntheticSorry | none => false
            synthOf := synthOf.insert s b
            pure b
        let prev := (sorries.get? u).map (·.2.2) |>.getD false
        sorries := sorries.insert u (modOf mn env s, line, prev || synth)
        if !srs.contains u.toString then srs := srs.push u.toString
      | .req c => rqs := rqs.push c.toString
      | .opq _ | .mention _ => pure ()
    let mut oks : Array String := #[]
    for it in opqT.sets[oid]! do
      let .opq o := it | continue
      let k ← match opqIdx.get? o with
        | some k => pure k
        | none =>
          opqIdx := opqIdx.insert o opqList.size; opqList := opqList.push o; pure (opqList.size - 1)
      oks := oks.push (toString k)
    let line := match declRangeExt.find? env r with | some d => d.range.pos.line | none => 0
    let uses := rootUses[ri]!
    let sd := sdOf[ri]!
    let mut dks : Array String := #[]
    for d in sd do
      let k ← match defIdx.get? d with
        | some k => pure k
        | none =>
          defIdx := defIdx.insert d defList.size; defList := defList.push d; pure (defList.size - 1)
      dks := dks.push (toString k)
    let jl (a : Array Name) := ",".intercalate (a.toList.map (jstr ·.toString))
    out.putStrLn s!"\{\"t\":\"root\",\"name\":{jstr r.toString},\"module\":{jstr (modOf mn env r).toString},\"line\":{line},\"axioms\":[{",".intercalate axs.toList}],\"sorries\":[{",".intercalate (srs.toList.map jstr)}],\"uses\":[{jl uses}],\"defs\":[{",".intercalate dks.toList}],\"errorf\":[{",".intercalate (efs.toList.map jstr)}],\"opaques\":[{",".intercalate oks.toList}],\"requires\":[{",".intercalate (rqs.toList.map jstr)}]}"
  -- (in the order of the names, as before the numbering: `etc/axiom-tok-check.py` walks them so)
  let axSorted := axList.qsort Name.quickLt
  let defSorted := defList.qsort Name.quickLt
  for a in axSorted do
    let line := match declRangeExt.find? env a (level := .private) with
      | some d => d.range.pos.line | none => 0
    let doc := (← findDocString? env a).getD ""
    let mens := opqT.sets[opqMemo.getD a 0]!.filterMap fun
      | .mention c => if c != a then some (jstr c.toString) else none
      | _ => none
    let fp := match env.find? a with | some ci => toString (meaningHash ci) | none => ""
    let dfp := match dfps.get? a with | some h => toString h | none => ""
    out.putStrLn s!"\{\"t\":\"axiom\",\"i\":{axIdx.getD a 0},\"name\":{jstr a.toString},\"module\":{jstr (modOf mn env a).toString},\"line\":{line},\"doc\":{jstr doc},\"fp\":{jstr fp},\"dfp\":{jstr dfp},\"mentions\":[{",".intercalate mens.toList}]}"
  -- the deep fingerprints' nodes: name, `nodeHash` and the nodes among their `opaqueDeps`
  let nodeIdx : Std.HashMap Name Nat := dnodes.foldl (init := {}) fun m n => m.insert n m.size
  for n in dnodes do
    let ds := (opqDeps.getD n #[]).filterMap fun d => (nodeIdx.get? d).map toString
    out.putStrLn s!"\{\"t\":\"dh\",\"i\":{nodeIdx.getD n 0},\"name\":{jstr n.toString},\"h\":{jstr (toString (dnh.getD n 0))},\"d\":[{",".intercalate ds.toList}]}"
  for o in opqList.qsort Name.quickLt do
    let line := match declRangeExt.find? env o (level := .private) with
      | some d => d.range.pos.line | none => 0
    let doc := (← findDocString? env o).getD ""
    out.putStrLn s!"\{\"t\":\"opaque\",\"i\":{opqIdx.getD o 0},\"name\":{jstr o.toString},\"module\":{jstr (modOf mn env o).toString},\"line\":{line},\"doc\":{jstr doc}}"
  for (s, (m, line, synth)) in sorries.toList do
    out.putStrLn s!"\{\"t\":\"sorry\",\"name\":{jstr s.toString},\"module\":{jstr m.toString},\"line\":{line},\"synthetic\":{synth}}"
  for c in errorfs.toList do
    let (u, line) := rootOf env c
    out.putStrLn s!"\{\"t\":\"errorf\",\"name\":{jstr c.toString},\"user\":{jstr u.toString},\"module\":{jstr (modOf mn env c).toString},\"line\":{line}}"
  for (c, is, ex) in bodySteps parts mn env roots.size graph do
    let (u, line) := rootOf env c
    out.putStrLn s!"\{\"t\":\"body\",\"user\":{jstr u.toString},\"module\":{jstr (modOf mn env c).toString},\"line\":{line},\"exposed\":{ex},\"impls\":[{",".intercalate (is.toList.map (jstr ·.toString))}]}"
  for d in defSorted do
    let some ci := env.find? d | continue
    let (l0, l1) := match declRangeExt.find? env d (level := .private) with
      | some r => (r.range.pos.line, r.range.endPos.line) | none => (0, 0)
    out.putStrLn s!"\{\"t\":\"def\",\"i\":{defIdx.getD d 0},\"name\":{jstr d.toString},\"module\":{jstr (modOf mn env d).toString},\"line\":{l0},\"endLine\":{l1},\"kind\":{jstr (kindOf ci)}}"
  IO.eprintln s!"tcb: output in {(← IO.monoMsNow) - t2} ms"
  -- exit without freeing the environment (tearing it down took a minute of the largest run)
  out.flush
  IO.Process.exit 0
