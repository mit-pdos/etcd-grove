import Lean
open Lean

/-!
The polarity walk: which axioms mention a definition, at which sign, and whether inside an invariant. Run by
`etc/polwalk.py` (its docstring is the usage); prints one JSON object per line.

From each axiom's type, definitions are unfolded down to the targets. A sign is what the axiom does with an occurrence:

- `+`: it claims it (a conclusion, a postcondition);
- `-`: it receives it (the domains of `→`/`∀`, the left sides of `-∗`, `→`, `⊢`; `¬`), a precondition;
- `±inv-`, `±inv+`: the occurrence is in the body of an invariant that the axiom receives (`-`) or provides (`+`). Whoever
  opens an invariant gets its body and owes it, so the body counts at both signs, and the reviewer's question for a
  received one is: does the axiom restore it?

The type of the variable of a separation-logic `∀` (Iris's `BIBase.forall (fun x : α => P x)`) is `-` like a Lean `∀`'s, and that
of an `∃` is `+`; the type of a variable that any other lambda binds is `+` and `-` (a postcondition's value, a function given
to a constant). Until 2026-12-28 the walk gave all three the sign of the place: it printed `+` for the hypothesis `H` of a
claimed `iprop(∀ (_ : H), P)`.

An occurrence under `=`, `↔`, `∗-∗`, `⊣⊢`, in an atomic update or in a class about a proposition (`Persistent P`, ...) is
`+` and `-`. The four are bits of a set (`Sg`): one name can occur at several.

Invariants: `Iris.inv` (and `own_inv`, `ownI`, below it). Every other form of the tree is a definition over `Iris.inv` that the
walk unfolds: Iris's `cinv` and `na_inv`, Perennial's locks (`isMutex`, `isLock`, `ownRWMutex`), thread pools and channel
idioms, and this repository's own. The self-test shows it for the first four.

A definition's parameter has the signs of its uses in the body, passed on to the argument at each application; a constant
that is not unfolded (Lean's, Iris's: the quantifiers, `□`, `▷`, `∗`, `WP`, ...) passes its own sign on. What the walk does not
see: a class projection of a variable (`I.data.roC`), the body of a recursive definition at its recursive occurrences (its
arguments count at both signs), and an `opaque` without a body.

args: MODULE... [--ax=NAME...] [--tg=NAME...] [--selftest=FILE] [--no-inv]
-/

abbrev Sg := Nat   -- 1: +, 2: -, 4: ±inv+, 8: ±inv-
def flp (s : Sg) : Sg :=
  (if s &&& 1 != 0 then 2 else 0) ||| (if s &&& 2 != 0 then 1 else 0) |||
  (if s &&& 4 != 0 then 8 else 0) ||| (if s &&& 8 != 0 then 4 else 0)
/-- A place of signs `v` in something at signs `p`; what is inside an invariant stays there, whatever its place in it. -/
def comp (p v : Sg) : Sg :=
  if v == 0 then 0 else
  (if p &&& 1 != 0 then v else 0) ||| (if p &&& 2 != 0 then flp v else 0) ||| (p &&& 12)
def sgStr : Sg → String | 1 => "+" | 2 => "-" | 4 => "±inv+" | 8 => "±inv-" | n => toString n

def lastStr (n : Name) : String := match n with | .str _ s => s | _ => ""
def isBI (n : Name) : Bool := (`Iris).isPrefixOf n && n.components.contains `BI
/-- A connective whose last argument but one is flipped. -/
def isFlip2 (n : Name) : Bool :=
  isBI n && ["wand", "imp", "entails", "Entails", "wandM"].contains (lastStr n)
def isBoth (n : Name) : Bool :=
  n == ``Eq || n == ``Iff || n == ``HEq || n == ``Ne ||
  (isBI n && ["iff", "wandIff", "wand_iff", "BiEntails", "Persistent", "Affine", "Absorbing", "Intuitionistic",
    "Timeless", "atomic_update", "atomic_acc"].contains (lastStr n)) ||
  lastStr n == "atomic_update" || lastStr n == "atomic_acc"
/-- A quantifier written as a function (`Q (fun x : α => P x)`, not a `forallE`), last arguments `α` and the predicate: what
the sign of `α` is in it. A universal receives its variable, so a hypothesis `∀ (_ : H), P` in an `iprop` is received; an
existential gives it. -/
def binderSg (n : Name) : Option Sg :=
  if isBI n && lastStr n == "forall" then some 2
  else if isBI n && lastStr n == "exists" || [``Exists, ``Sigma, ``PSigma, ``Subtype].contains n then some 1
  else none
def isSForall (n : Name) : Bool := isBI n && lastStr n == "sForall"
def isInv (n : Name) : Bool := [`Iris.inv, `Iris.own_inv, `Iris.ownI].contains n

structure Info where
  vars : Array Sg := #[]
  edges : Array (Name × Sg) := #[]
  deriving Inhabited
structure S where
  memo : Std.HashMap Name Info := {}
  busy : Std.HashSet Name := {}
structure W where        -- one body's accumulator: its parameters' signs, and its constants'
  vars : Array Sg
  edges : Std.HashMap Name Sg := {}

structure Cfg where
  env : Environment
  invRule : Bool := true

/-- Lean's, its libraries' and Iris's definitions are not unfolded, but Iris's invariants built from `inv`; nor are class
projections and Perennial's weakest preconditions. -/
def unfoldable (c : Cfg) (n : Name) : Bool :=
  if c.env.isProjectionFn n || isFlip2 n || isBoth n || isInv n then false else
  match c.env.getModuleIdxFor? n with
  | none => true
  | some ix =>
    let m := c.env.header.moduleNames[ix.toNat]!
    if [`Init, `Std, `Lean, `Lake, `Batteries, `Qq, `Mathlib].contains m.getRoot then false
    else if m.getRoot == `Iris then
      [`CInvariants, `NaInvariants, `InvHeap, `Boxes].any fun x => lastStr m == lastStr x
    else if m.getRoot == `Perennial then !(n.components.any fun x => x == `wp || x == `WP)
    else true

variable (c : Cfg)
mutual
/-- `k` parameters lie below `d` local binders. -/
partial def go (e : Expr) (p : Sg) (d : Nat) : StateT W (StateT S IO) Unit := do
  if p == 0 then return
  match e with
  | .bvar i => if i ≥ d then
      let w ← get; let k := w.vars.size
      if i - d < k then
        let j := k - 1 - (i - d)
        set { w with vars := w.vars.modify j (· ||| p) }
  | .forallE _ t b _ => go t (comp p 2) d; go b p (d+1)
  | .lam _ t b _ => go t (comp p 3) d; go b p (d+1)
  | .letE _ t v b _ => go t p d; go v (comp p 3) d; go b p (d+1)
  | .mdata _ b | .proj _ _ b => go b p d
  | .const n _ => modify fun w => { w with edges := w.edges.insert n ((w.edges.getD n 0) ||| p) }
  | .app .. =>
    if e.getAppFn.isLambda then
      go e.headBeta p d
      return
    let f := e.getAppFn; let args := e.getAppArgs
    match f with
    | .const n _ =>
      go f p d
      if isFlip2 n && args.size ≥ 2 then
        for i in [0:args.size] do go args[i]! (if i == args.size - 2 then comp p 2 else p) d
      else if n == ``Not then for a in args do go a (comp p 2) d
      else if isBoth n then for a in args do go a (comp p 3) d
      else if isInv n && c.invRule then for a in args do go a (comp p 4) d
      else if let some q := binderSg n then
        -- a quantifier's domain: its `α`, and the type of the variable its predicate binds
        for i in [0:args.size] do
          if i + 2 == args.size then go args[i]! (comp p q) d
          else if i + 1 == args.size then goPred args[i]! p (comp p q) d
          else go args[i]! p d
      else if isSForall n && args.size > 0 then     -- `sForall Ψ` is `∀ P, Ψ P → P`
        for i in [0:args.size] do go args[i]! (if i + 1 == args.size then comp p 2 else p) d
      else
        let vi ← (info n)
        for i in [0:args.size] do
          go args[i]! (comp p (vi.vars.getD i 1)) d
    | _ => go f p d; for a in args do go a (comp p 3) d
  | _ => pure ()
/-- The predicate of a quantifier at signs `p`, its variable's type at `q`. -/
partial def goPred (e : Expr) (p q : Sg) (d : Nat) : StateT W (StateT S IO) Unit :=
  match e with
  | .lam _ t b _ => do go t q d; go b p (d+1)
  | .mdata _ b => goPred b p q d
  | _ => go e p d
partial def info (n : Name) : StateT S IO Info := do
  let s ← get
  if let some r := s.memo[n]? then return r
  if s.busy.contains n then return { vars := (List.replicate 64 3).toArray }
  unless unfoldable c n do return {}
  modify fun s => { s with busy := s.busy.insert n }
  let r ← match c.env.find? n with
    | some (.defnInfo x) => some <$> body x.value
    | some (.opaqueInfo x) => some <$> body x.value
    | some (.inductInfo i) => do        -- a structure's fields at the structure's sign
        let mut vs : Array Sg := (List.replicate i.numParams 0).toArray
        let mut es : Std.HashMap Name Sg := {}
        for k in i.ctors do
          if let some cc := c.env.find? k then
            let mut t := cc.type
            for _ in [0:i.numParams] do if let .forallE _ _ b _ := t then t := b
            let act : StateT W (StateT S IO) Unit := do
              let mut t := t; let mut d := 0
              while t.isForall do
                if let .forallE _ dom b _ := t then go dom 1 d; t := b; d := d + 1
            let ((), w) ← act.run { vars := vs, edges := es }
            vs := w.vars; es := w.edges
        pure (some ({ vars := vs, edges := es.toArray } : Info))
    | _ => pure none
  let r := r.getD {}
  modify fun s => { s with busy := s.busy.erase n, memo := s.memo.insert n r }
  return r
partial def body (v : Expr) : StateT S IO Info := do
  let mut b := v; let mut k := 0
  while b.isLambda do b := b.bindingBody!; k := k + 1
  let ((), w) ← (go b 1 0).run { vars := (List.replicate k 0).toArray }
  return { vars := w.vars, edges := w.edges.toArray }
end

def nodeStr (x : Name × Sg) : String := s!"{x.1} {sgStr x.2}"

/-- Walk `axs` breadth first; one line per axiom: for each target and sign, a shortest path and the direct mentions. -/
def walk (axs tgs : Array Name) : IO Unit := do
  let mut st : S := {}
  for ax in axs do
    let some ci := c.env.find? ax | continue
    let (((), w), st1) ← ((go c ci.type 1 0).run { vars := #[] }).run st
    st := st1
    let root := (ax, 1)
    let mut par : Std.HashMap (Name × Sg) (Array (Name × Sg)) := {}
    let mut first : Std.HashMap (Name × Sg) (Name × Sg) := {}
    let mut q : Array (Name × Sg) := #[root]
    let mut i := 0
    while i < q.size do
      let x := q[i]!; i := i + 1
      let es ← if x == root then pure w.edges.toArray else do
        let (r, st1) ← (info c x.1).run st; st := st1; pure r.edges
      for (m, s) in es do
        for b in [1, 2, 4, 8] do
          if (comp x.2 s) &&& b != 0 then
            let y := (m, b)
            if tgs.contains m then par := par.insert y ((par.getD y #[]).push x)
            if y != root && !first.contains y then first := first.insert y x; q := q.push y
    let mut hits : Array Json := #[]
    for t in tgs do for b in [1, 2, 4, 8] do
      let y := (t, b)
      if first.contains y then
        let mut path := #[nodeStr y]; let mut cur := y
        while first.contains cur && cur != root do cur := first.get! cur; path := path.push (nodeStr cur)
        hits := hits.push (Json.mkObj [("tg", toString t), ("sign", sgStr b), ("path", toJson path),
          ("from", toJson ((par.getD y #[]).map nodeStr))])
    IO.println (Json.mkObj [("t", "ax"), ("name", toString ax), ("visited", q.size), ("hits", Json.arr hits)]).compress

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let mods := (args.filter (!·.startsWith "--")).toArray.map String.toName
  let opt (o : String) := (args.filterMap fun a => (a.dropPrefix? o).map (·.toString.toName)).toArray
  let mut env ← importModules (mods.map fun m => { module := m, importAll := true }) {} (loadExts := true)
  let file : Option String := args.findSome? fun a => (a.dropPrefix? "--selftest=").map (·.toString)
  if let some f := file then
    let src ← IO.FS.readFile f
    let s ← Elab.IO.processCommands (Parser.mkInputContext src f) {} (Elab.Command.mkState env {} {})
    for m in s.commandState.messages.toList do
      if m.severity == .error then
        IO.println (Json.mkObj [("t", "elab-error"), ("msg", ← m.toString)]).compress
    env := s.commandState.env
  -- the axioms of the modules outside the libraries and Perennial, and every constant a target name ends
  let lib : List Name := [`Init, `Std, `Lean, `Lake, `Iris, `Batteries, `Qq, `Mathlib, `Perennial]
  let sfx (n x : Name) : Bool := lastStr n == lastStr x && ("." ++ n.toString).endsWith ("." ++ x.toString)
  let axo := opt "--ax="; let tgo := opt "--tg="
  let mut axs : Array Name := #[]; let mut tgs : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if n.isInternal then continue
    if tgo.any (sfx n) then tgs := tgs.push n
    if let .axiomInfo _ := ci then
      let own := match env.getModuleIdxFor? n with
        | none => true
        | some ix => !lib.contains (env.header.moduleNames[ix.toNat]!).getRoot
      if own && (axo.isEmpty || axo.any (sfx n)) then axs := axs.push n
  let srt (a : Array Name) := a.qsort fun x y => x.toString < y.toString
  axs := srt axs; tgs := srt tgs
  IO.println (Json.mkObj [("t", "names"), ("axioms", toJson (axs.map toString)), ("targets", toJson (tgs.map toString))]).compress
  walk { env, invRule := !args.contains "--no-inv" } axs tgs
  IO.println (Json.mkObj [("t", "done")]).compress
  return 0
