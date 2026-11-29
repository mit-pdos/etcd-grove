/-
Lean-first (no Rocq counterpart).

# Antithesis's TLA+ model of hashicorp raft in Lean: values (#68 H1, 2026-11-29)

The Lean transcription of Antithesis's `HashicorpRaft.tla` (M) and `RaftBinding.tla` (B), vendored
under `third_party/hashicorp-raft-formalized/spec/` and cited with line numbers, as etcd's
(`Proof/github_com/mit_pdos/etcd_grove/examples/raft/antithesis/check/Tla/`,
`notes/antithesis-check-design.md` §10): it mirrors the Go transcription
(`examples/dsverify/hraft/examples/antithesis/check`, package `check`) definition by definition,
with the Go's names (lower camel case: `SetAdd` is `setAdd`, a method `s.Boot` is `State.boot`), so
that the proof that the Go checker computes what these definitions say follows the Go function by
function; each definition's comment names the Go function and the TLA+ definition it transcribes.

Values, as the Go's:

- a string is a `GoString` (Perennial's byte list, the very value a Go string is); `Nil` is
  `Config.nil` (`""` in every configuration);
- numbers are `Int` (TLA+'s; the Go's 64-bit `int`, which the checker's spec bounds);
- a set of servers is a sorted (`go.GoStringLt`) list without duplicates (`SSet`);
- a sequence is a `List` (TLA+'s `s[k]` is `s[k-1]`); a record a structure; a function on `Server`
  a list indexed like `Config.server`; a function on terms a list of (term, value) pairs sorted by
  term (`TermFn`); `done[n]` a list of (fact, count) pairs (`DoneItem`);
- a report is the Go's `Event` as it is, with its `has`/`bad` bit sets (`Nat`s, the Go's `uint32`s):
  `"f" \in DOMAIN ev` is the field's bit in `has`, and a field present with a value of a kind the
  binding cannot read there has its bit in `bad` too (reading it is an evaluation error);
- the Go's nil-or-pointer `*Undo`, `*Fact` are `Option`s.

Where TLC stops with an evaluation error (the Go panics with an `EvalError`), or where the Go
panics with a `NondetError` (two different successors), a definition is in `EvalM := Except
String`. Conjunctions are evaluated in the Go's (= the TLA+'s) order: `andM a b` is `b` only when
`a` is `true`, so an error in `b` counts only where the Go evaluates `b`.

This file holds the types (fixed first, 2026-11-29, so that the transcription's files can be
written in parallel) and the operations of `types.go`, `event.go` and `state.go`.
-/
module

public import Perennial.Golang.Defn.String

@[expose] public section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

/-- Where TLC stops with an evaluation error (Go: a panic with an `EvalError` or a
`NondetError`). -/
abbrev EvalM := Except String

/-- An evaluation error (Go: `evalError`). -/
def evalError {α : Type} (what : String) : EvalM α := throw what

/-- Two different successors (Go: `nondet`, a panic with a `NondetError`). -/
def nondet {α : Type} (what : String) : EvalM α := throw ("two successors: " ++ what)

/-- `a /\ b`, `b` evaluated only where `a` holds (Go: `&&`). -/
def andM (a b : EvalM Bool) : EvalM Bool := do if (← a) then b else pure false

/-- `a \/ b`, `b` evaluated only where `a` does not hold (Go: `||`). -/
def orM (a b : EvalM Bool) : EvalM Bool := do if (← a) then pure true else b

/-- A string of the stream or the model (Go: `string`). -/
abbrev Str := GoString

/-! ## Sets of servers (Go: `Set`) -/

/-- A finite set of server names: sorted by `go.GoStringLt`, without duplicates (Go: `Set`). -/
abbrev SSet := List Str

/-! ## Entries, facts, records -/

/-- M 75 `Entry`: `[term |-> t, type |-> ty, value |-> v]`, its value a string (a command's
payload, `Nil` for the others) (Go: `Entry`). -/
structure Entry where
  term : Int := 0
  type : Str := []
  value : Str := []
  deriving DecidableEq, Repr, Inhabited

/-- A fact of `msgs`, one of seven shapes (Go: `Fact`, whose comment lists them); the fields a
shape lacks are zero, so `=` is TLA+'s equality of the records. -/
structure Fact where
  type : Str := []
  src : Str := []
  dst : Str := []
  term : Int := 0
  lastLogIndex : Int := 0
  lastLogTerm : Int := 0
  prevLogIndex : Int := 0
  prevLogTerm : Int := 0
  entries : List Entry := []
  commit : Int := 0
  index : Int := 0
  deriving DecidableEq, Repr, Inhabited

/-- M 210 `[voter |-> i, term |-> t, cand |-> c]` (Go: `VoteRec`). -/
structure VoteRec where
  voter : Str
  term : Int
  cand : Str
  deriving DecidableEq, Repr, Inhabited

/-- M 231 `[server |-> i, term |-> t]` (Go: `LeaderRec`). -/
structure LeaderRec where
  server : Str
  term : Int
  deriving DecidableEq, Repr, Inhabited

/-- M 50-52 `[term |-> t, index |-> k]` (Go: `Confirmed`). -/
structure Confirmed where
  term : Int := 0
  index : Int := 0
  deriving DecidableEq, Repr, Inhabited

/-- A function from terms, as its points sorted by term (Go: `TermLogs`, `TermInts`). -/
abbrev TermFn (α : Type) := List (Int × α)

/-- One point of `done[n]` (B 14, 573-578; Go: `DoneItem`): `c` copies of the append request `m`
sent and not replied to. -/
structure DoneItem where
  m : Fact
  c : Int
  deriving DecidableEq, Repr, Inhabited

/-! ## Reports (Go: `event.go`) -/

/-- A report's `value` (stable.set; Go: `Scalar`): a number or a string. -/
structure Scalar where
  isStr : Bool := false
  str : Str := []
  int : Int := 0
  deriving DecidableEq, Repr, Inhabited

/-- A reported request (Go: `Req`), with its `has`/`bad` bit sets (Go: `QTerm`, ...). -/
structure Req where
  has : Nat := 0
  bad : Nat := 0
  term : Int := 0
  lastLogIndex : Int := 0
  lastLogTerm : Int := 0
  prevLogIndex : Int := 0
  prevLogTerm : Int := 0
  entries : List Entry := []
  commit : Int := 0
  index : Int := 0
  lastTerm : Int := 0
  deriving DecidableEq, Repr, Inhabited

/-- A reported response (Go: `Resp`), with its `has`/`bad` bit sets (Go: `RGranted`, ...). -/
structure Resp where
  has : Nat := 0
  bad : Nat := 0
  granted : Bool := false
  success : Bool := false
  term : Int := 0
  deriving DecidableEq, Repr, Inhabited

/-- One report of the stream (Go: `Event`; TraceKit's `StreamEvent(i)`), with its `has`/`bad` bit
sets (Go: `FE`, `FNode`, ...). -/
structure Event where
  has : Nat := 0
  bad : Nat := 0
  e : Str := []
  node : Str := []
  term : Int := 0
  voteTerm : Int := 0
  voteFor : Str := []
  lastIndex : Int := 0
  lastTerm : Int := 0
  snapIndex : Int := 0
  snapTerm : Int := 0
  firstIndex : Int := 0
  key : Str := []
  value : Scalar := {}
  first : Int := 0
  entries : List Entry := []
  frm : Int := 0
  to : Int := 0
  role : Str := []
  kind : Str := []
  peer : Str := []
  src : Str := []
  req : Req := {}
  resp : Resp := {}
  commit : Int := 0
  index : Int := 0
  entry : Entry := {}
  deriving DecidableEq, Repr, Inhabited

/-! ## The binding's state (Go: `state.go`) -/

/-- The model's constants (M 24-28; Go: `Config`). -/
structure Config where
  server : SSet
  nil : Str := []
  preVote : Bool
  snapshots : Bool
  deriving DecidableEq, Repr, Inhabited

/-- `LastWrite(pre @@ [msgs |-> ..., votes |-> ...])`'s record (B 72-79; Go: `Undo`). -/
structure Undo where
  term : Int := 0
  voteTerm : Int := 0
  voteFor : Str := []
  keep : Int := 0
  suffix : List Entry := []
  confirmed : Confirmed := {}
  snap : List Entry := []
  base : Int := 0
  msgs : List Fact := []
  votes : List VoteRec := []
  deriving DecidableEq, Repr, Inhabited

/-- A state of the binding (B 10-25 with M 39-62; Go: `State`): every variable but `commits` and
`applied`; per-server variables are lists indexed like `cfg.server`. `undo[n]` is `none` for
`NoWrite` (`<<>>`), `pending[n]` `none` for `<<>>`. -/
structure State where
  cfg : Config
  -- HashicorpRaft's variables
  currentTerm : List Int := []
  voteTerm : List Int := []
  voteFor : List Str := []
  log : List (List Entry) := []
  snap : List (List Entry) := []
  base : List Int := []
  role : List Str := []
  commitIndex : List Int := []
  lastApplied : List Int := []
  transfer : List Bool := []
  confirmed : List Confirmed := []
  msgs : List Fact := []
  votes : List VoteRec := []
  leaders : List LeaderRec := []
  ledLog : TermFn (List Entry) := []
  -- RaftBinding's variables
  i : Int := 0
  ready : SSet := []
  undo : List (Option Undo) := []
  done : List (List DoneItem) := []
  pending : List (Option Fact) := []
  chain : List Entry := []
  termLen : TermFn Int := []
  srvLen : List Int := []
  viol : SSet := []
  tn : SSet := []
  junk : List Int := []
  deriving DecidableEq, Repr, Inhabited

/-! ## Operations of `types.go` -/

/-- Go: `strLess`, `a < b` on strings. -/
def strLess (a b : Str) : Bool := decide (go.GoStringLt a b)

/-- `s \cup {x}` (Go: `SetAdd`): `x` inserted before the first element not below it. -/
def setAdd (s : SSet) (x : Str) : SSet :=
  let k := (s.takeWhile (fun y => strLess y x)).length
  if s[k]? = some x then s else s.take k ++ x :: s.drop k

/-- `x \in s` (Go: `Set.Has`). -/
def SSet.has (s : SSet) (x : Str) : Bool := s.contains x

/-- `s \ {x}` (Go: `SetRemove`). -/
def setRemove (s : SSet) (x : Str) : SSet :=
  if !s.has x then s else s.filter (fun y => y != x)

/-- The set of the elements of a list (Go: `SetOf`). -/
def setOf (xs : List Str) : SSet := xs.foldl setAdd []

/-- `s \cup t` (Go: `Set.Union`). -/
def SSet.union (s t : SSet) : SSet := t.foldl setAdd s

/-- `s \ t` (Go: `Set.Minus`). -/
def SSet.minus (s t : SSet) : SSet := s.filter (fun x => !t.has x)

/-- `s = t` (Go: `Set.Equal`): same length, then elementwise. -/
def SSet.equal (s t : SSet) : Bool := if s.length ≠ t.length then false else s == t

/-- `a = b` on sequences of entries (Go: `EntriesEqual`): same length, then elementwise. -/
def entriesEqual (a b : List Entry) : Bool := if a.length ≠ b.length then false else a == b

/-- `l[k]`, an error outside `1..Len(l)` (Go: `At`). -/
def atE (l : List Entry) (k : Int) : EvalM Entry :=
  if k < 1 ∨ k > l.length then evalError "a sequence of entries applied outside its domain"
  else pure (l[(k - 1).toNat]!)

/-- `SubSeq(s, m, n)` (Go: `SubSeq`): `<<>>` when `m > n`, else `s[m..n]`, an error outside
`1..Len(s)`. -/
def subSeq (s : List Entry) (m n : Int) : EvalM (List Entry) :=
  if m > n then pure []
  else if m < 1 ∨ n > s.length then evalError "SubSeq outside the sequence"
  else pure ((s.drop (m - 1).toNat).take (n - m + 1).toNat)

/-- `a \o b` (Go: `Concat`). -/
def concat (a b : List Entry) : List Entry := a ++ b

/-- M 72 `IsPrefix(a, b) == Len(a) <= Len(b) /\ a = SubSeq(b, 1, Len(a))` (Go: `IsPrefix`). -/
def isPrefix (a b : List Entry) : EvalM Bool :=
  if a.length ≤ b.length then do pure (entriesEqual a (← subSeq b 1 a.length)) else pure false

/-- M 73 `TermAt(l, k) == IF k > 0 /\ k <= Len(l) THEN l[k].term ELSE 0` (Go: `TermAt`). -/
def termAt (l : List Entry) (k : Int) : Int :=
  if k > 0 ∧ k ≤ l.length then (l[(k - 1).toNat]!).term else 0

/-- M 69 `Min` (Go: `Min`). -/
def imin (a b : Int) : Int := if a ≤ b then a else b

/-- M 70 `Max` (Go: `Max`). -/
def imax (a b : Int) : Int := if a ≥ b then a else b

/-- TLC's order of numbers, `-1`, `0` or `1` (Go: `cmpInt`). -/
def cmpInt (a b : Int) : Int := if a < b then -1 else if a > b then 1 else 0

/-- TLC's order of strings, the byte order (Go: `cmpStr`). -/
def cmpStr (a b : Str) : Int := if strLess a b then -1 else if strLess b a then 1 else 0

/-- The loop of `compareEntries`: entry by entry, an entry field by field (term, type, value),
the first difference deciding. -/
def compareEntriesAux : List Entry → List Entry → Int
  | x :: xs, y :: ys =>
    let c := cmpInt x.term y.term
    if c ≠ 0 then c else
    let c := cmpStr x.type y.type
    if c ≠ 0 then c else
    let c := cmpStr x.value y.value
    if c ≠ 0 then c else compareEntriesAux xs ys
  | _, _ => 0

/-- TLC's order of two sequences of entries (Go: `compareEntries`): by length, then entry by
entry. -/
def compareEntries (a b : List Entry) : Int :=
  if a.length ≠ b.length then cmpInt a.length b.length else compareEntriesAux a b

/-- `f = g` (Go: `Fact.Equal`), field by field in the Go's order. -/
def Fact.equal (f g : Fact) : Bool :=
  f.type == g.type && f.src == g.src && f.dst == g.dst && f.term == g.term &&
    f.lastLogIndex == g.lastLogIndex && f.lastLogTerm == g.lastLogTerm &&
    f.prevLogIndex == g.prevLogIndex && f.prevLogTerm == g.prevLogTerm && f.commit == g.commit &&
    f.index == g.index && entriesEqual f.entries g.entries

/-- TLC's order of two append requests, field by field in the order of their names: commit, dst,
entries, prevLogIndex, prevLogTerm, src, term, type (Go: `compareAppend`). -/
def compareAppend (a b : Fact) : Int :=
  let c := cmpInt a.commit b.commit
  if c ≠ 0 then c else
  let c := cmpStr a.dst b.dst
  if c ≠ 0 then c else
  let c := compareEntries a.entries b.entries
  if c ≠ 0 then c else
  let c := cmpInt a.prevLogIndex b.prevLogIndex
  if c ≠ 0 then c else
  let c := cmpInt a.prevLogTerm b.prevLogTerm
  if c ≠ 0 then c else
  let c := cmpStr a.src b.src
  if c ≠ 0 then c else
  let c := cmpInt a.term b.term
  if c ≠ 0 then c else cmpStr a.type b.type

/-- `f \in s` (Go: `factsHas`). -/
def factsHas (s : List Fact) (f : Fact) : Bool := s.any (fun g => g.equal f)

/-- `s \cup {f}`, `f` appended if new (Go: `factsAdd`). -/
def factsAdd (s : List Fact) (f : Fact) : List Fact := if factsHas s f then s else s ++ [f]

/-- `s \ t` (Go: `factsMinus`). -/
def factsMinus (s t : List Fact) : List Fact := s.filter (fun f => !factsHas t f)

/-- `v \in s` (Go: `votesHas`). -/
def votesHas (s : List VoteRec) (v : VoteRec) : Bool := s.any (fun w => w == v)

/-- `s \cup {v}`, `v` appended if new (Go: `votesAdd`). -/
def votesAdd (s : List VoteRec) (v : VoteRec) : List VoteRec := if votesHas s v then s else s ++ [v]

/-- `s \ t` (Go: `votesMinus`). -/
def votesMinus (s t : List VoteRec) : List VoteRec := s.filter (fun v => !votesHas t v)

/-- `l \in s` (Go: `leadersHas`). -/
def leadersHas (s : List LeaderRec) (l : LeaderRec) : Bool := s.any (fun m => m == l)

/-- `s \cup {l}`, `l` appended if new (Go: `leadersAdd`). -/
def leadersAdd (s : List LeaderRec) (l : LeaderRec) : List LeaderRec :=
  if leadersHas s l then s else s ++ [l]

/-- `t \in DOMAIN f` (Go: `TermLogs.Has`, `TermInts.Has`). -/
def TermFn.has {α : Type} (f : TermFn α) (t : Int) : Bool := f.any (fun p => p.1 == t)

/-- `f[t]`, an error outside the domain (Go: `TermLogs.Get`, `TermInts.Get`: the first point at
`t`). -/
def TermFn.get {α : Type} (f : TermFn α) (t : Int) : EvalM α :=
  match f.find? (fun p => p.1 == t) with
  | some p => pure p.2
  | none => evalError "a function on terms applied outside its domain"

/-- `[u \in DOMAIN f \cup {t} |-> IF u = t THEN v ELSE f[u]]` (M 221 `WithLed`; Go:
`TermLogs.With`, `TermInts.With`): `(t, v)` before the first point at or above `t`, which it
replaces if at `t`. -/
def TermFn.with {α : Type} : TermFn α → Int → α → TermFn α
  | [], t, v => [(t, v)]
  | p :: ps, t, v =>
    if t ≤ p.1 then (t, v) :: (if p.1 = t then ps else p :: ps) else p :: TermFn.with ps t v

/-- B 577 `Count(f, m) == IF m \in DOMAIN f THEN f[m] ELSE 0` (Go: `Count`). -/
def count (f : List DoneItem) (m : Fact) : Int :=
  match f.find? (fun p => p.m.equal m) with
  | some p => p.c
  | none => 0

/-- B 578 `Bump(f, m, d) == [x \in DOMAIN f \cup {m} |-> IF x = m THEN Count(f, m) + d ELSE
f[x]]` (Go: `Bump`): the first point at `m` bumped, else `(m, d)` appended. -/
def bump : List DoneItem → Fact → Int → List DoneItem
  | [], m, d => [{ m := m, c := d }]
  | p :: ps, m, d => if p.m.equal m then { m := p.m, c := p.c + d } :: ps else p :: bump ps m d

end HraftCheck
end EtcdGrove
end Perennial
