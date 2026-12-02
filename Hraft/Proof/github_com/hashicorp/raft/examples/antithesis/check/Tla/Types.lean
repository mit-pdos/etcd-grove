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

/-! ## Operations of `event.go`

An accessor of the Go (`ev.term()`) is the field's name with `_` (`Event.term_`), the field itself
being the structure's. -/

/-- The fields a report may have, as bits of `Event.has` (and `Event.bad`) (Go: `FE`, ...). -/
def fE : Nat := 1 <<< 0
def fNode : Nat := 1 <<< 1
def fTerm : Nat := 1 <<< 2
def fVoteTerm : Nat := 1 <<< 3
def fVoteFor : Nat := 1 <<< 4
def fLastIndex : Nat := 1 <<< 5
def fLastTerm : Nat := 1 <<< 6
def fSnapIndex : Nat := 1 <<< 7
def fSnapTerm : Nat := 1 <<< 8
def fFirstIndex : Nat := 1 <<< 9
def fKey : Nat := 1 <<< 10
def fValue : Nat := 1 <<< 11
def fFirst : Nat := 1 <<< 12
def fEntries : Nat := 1 <<< 13
def fFrom : Nat := 1 <<< 14
def fTo : Nat := 1 <<< 15
def fRole : Nat := 1 <<< 16
def fKind : Nat := 1 <<< 17
def fPeer : Nat := 1 <<< 18
def fSrc : Nat := 1 <<< 19
def fReq : Nat := 1 <<< 20
def fResp : Nat := 1 <<< 21
def fCommit : Nat := 1 <<< 22
def fIndex : Nat := 1 <<< 23
def fEntry : Nat := 1 <<< 24

/-- The fields of a reported request, as bits of `Req.has` (Go: `QTerm`, ...). -/
def qTerm : Nat := 1 <<< 0
def qLastLogIndex : Nat := 1 <<< 1
def qLastLogTerm : Nat := 1 <<< 2
def qPrevLogIndex : Nat := 1 <<< 3
def qPrevLogTerm : Nat := 1 <<< 4
def qEntries : Nat := 1 <<< 5
def qCommit : Nat := 1 <<< 6
def qIndex : Nat := 1 <<< 7
def qLastTerm : Nat := 1 <<< 8

/-- The fields of a reported response, as bits of `Resp.has` (Go: `RGranted`, ...). -/
def rGranted : Nat := 1 <<< 0
def rSuccess : Nat := 1 <<< 1
def rTerm : Nat := 1 <<< 2

/-- The value read as a number: comparing a string with a number is an error (Go: `Scalar.int`). -/
def Scalar.int_ (v : Scalar) : EvalM Int :=
  if v.isStr then evalError "a string compared with a number (stable.set's value)" else pure v.int

/-- The value read as a server name (Go: `Scalar.str`). -/
def Scalar.str_ (v : Scalar) : EvalM Str :=
  if !v.isStr then evalError "a number compared with a string (stable.set's value)" else pure v.str

/-- A field of the request: an error if absent or of the wrong kind (Go: `Req.need`). -/
def Req.need (r : Req) (f : Nat) : EvalM Unit :=
  if r.has &&& f = 0 then evalError "a field the request does not have"
  else if r.bad &&& f ≠ 0 then evalError "a field of the request of the wrong kind"
  else pure ()

/-- Go: `Req.term`. -/
def Req.term_ (r : Req) : EvalM Int := do r.need qTerm; pure r.term

/-- Go: `Req.lastLogIndex`. -/
def Req.lastLogIndex_ (r : Req) : EvalM Int := do r.need qLastLogIndex; pure r.lastLogIndex

/-- Go: `Req.lastLogTerm`. -/
def Req.lastLogTerm_ (r : Req) : EvalM Int := do r.need qLastLogTerm; pure r.lastLogTerm

/-- Go: `Req.prevLogIndex`. -/
def Req.prevLogIndex_ (r : Req) : EvalM Int := do r.need qPrevLogIndex; pure r.prevLogIndex

/-- Go: `Req.prevLogTerm`. -/
def Req.prevLogTerm_ (r : Req) : EvalM Int := do r.need qPrevLogTerm; pure r.prevLogTerm

/-- Go: `Req.entries`. -/
def Req.entries_ (r : Req) : EvalM (List Entry) := do r.need qEntries; pure r.entries

/-- Go: `Req.commit`. -/
def Req.commit_ (r : Req) : EvalM Int := do r.need qCommit; pure r.commit

/-- Go: `Req.index`. -/
def Req.index_ (r : Req) : EvalM Int := do r.need qIndex; pure r.index

/-- Go: `Req.lastTerm`. -/
def Req.lastTerm_ (r : Req) : EvalM Int := do r.need qLastTerm; pure r.lastTerm

/-- A field of the response: an error if absent or of the wrong kind (Go: `Resp.need`). -/
def Resp.need (r : Resp) (f : Nat) : EvalM Unit :=
  if r.has &&& f = 0 then evalError "a field the response does not have"
  else if r.bad &&& f ≠ 0 then evalError "a field of the response of the wrong kind"
  else pure ()

/-- Go: `Resp.granted`. -/
def Resp.granted_ (r : Resp) : EvalM Bool := do r.need rGranted; pure r.granted

/-- Go: `Resp.success`. -/
def Resp.success_ (r : Resp) : EvalM Bool := do r.need rSuccess; pure r.success

/-- Go: `Resp.term`. -/
def Resp.term_ (r : Resp) : EvalM Int := do r.need rTerm; pure r.term

/-- TK 49 `Has(ev, f)`: the field is in the record, whatever its value (Go: `Event.has`). -/
def Event.has_ (ev : Event) (f : Nat) : Bool := ev.has &&& f != 0

/-- A field of the report: an error if absent or of the wrong kind (Go: `Event.need`). -/
def Event.need (ev : Event) (f : Nat) : EvalM Unit :=
  if ev.has &&& f = 0 then evalError "a field the report does not have"
  else if ev.bad &&& f ≠ 0 then evalError "a field of the report of the wrong kind"
  else pure ()

/-- Go: `Event.e`. -/
def Event.e_ (ev : Event) : EvalM Str := do ev.need fE; pure ev.e

/-- Go: `Event.node`. -/
def Event.node_ (ev : Event) : EvalM Str := do ev.need fNode; pure ev.node

/-- Go: `Event.term`. -/
def Event.term_ (ev : Event) : EvalM Int := do ev.need fTerm; pure ev.term

/-- Go: `Event.voteTerm`. -/
def Event.voteTerm_ (ev : Event) : EvalM Int := do ev.need fVoteTerm; pure ev.voteTerm

/-- Go: `Event.voteFor`. -/
def Event.voteFor_ (ev : Event) : EvalM Str := do ev.need fVoteFor; pure ev.voteFor

/-- Go: `Event.lastIndex`. -/
def Event.lastIndex_ (ev : Event) : EvalM Int := do ev.need fLastIndex; pure ev.lastIndex

/-- Go: `Event.lastTerm`. -/
def Event.lastTerm_ (ev : Event) : EvalM Int := do ev.need fLastTerm; pure ev.lastTerm

/-- Go: `Event.snapIndex`. -/
def Event.snapIndex_ (ev : Event) : EvalM Int := do ev.need fSnapIndex; pure ev.snapIndex

/-- Go: `Event.snapTerm`. -/
def Event.snapTerm_ (ev : Event) : EvalM Int := do ev.need fSnapTerm; pure ev.snapTerm

/-- Go: `Event.firstIndex`. -/
def Event.firstIndex_ (ev : Event) : EvalM Int := do ev.need fFirstIndex; pure ev.firstIndex

/-- Go: `Event.key`. -/
def Event.key_ (ev : Event) : EvalM Str := do ev.need fKey; pure ev.key

/-- Go: `Event.value`. -/
def Event.value_ (ev : Event) : EvalM Scalar := do ev.need fValue; pure ev.value

/-- Go: `Event.first`. -/
def Event.first_ (ev : Event) : EvalM Int := do ev.need fFirst; pure ev.first

/-- Go: `Event.entries`. -/
def Event.entries_ (ev : Event) : EvalM (List Entry) := do ev.need fEntries; pure ev.entries

/-- Go: `Event.from` (the field `frm`). -/
def Event.from_ (ev : Event) : EvalM Int := do ev.need fFrom; pure ev.frm

/-- Go: `Event.to`. -/
def Event.to_ (ev : Event) : EvalM Int := do ev.need fTo; pure ev.to

/-- Go: `Event.role`. -/
def Event.role_ (ev : Event) : EvalM Str := do ev.need fRole; pure ev.role

/-- Go: `Event.kind`. -/
def Event.kind_ (ev : Event) : EvalM Str := do ev.need fKind; pure ev.kind

/-- Go: `Event.peer`. -/
def Event.peer_ (ev : Event) : EvalM Str := do ev.need fPeer; pure ev.peer

/-- Go: `Event.src`. -/
def Event.src_ (ev : Event) : EvalM Str := do ev.need fSrc; pure ev.src

/-- Go: `Event.req`. -/
def Event.req_ (ev : Event) : EvalM Req := do ev.need fReq; pure ev.req

/-- Go: `Event.resp`. -/
def Event.resp_ (ev : Event) : EvalM Resp := do ev.need fResp; pure ev.resp

/-- Go: `Event.commit`. -/
def Event.commit_ (ev : Event) : EvalM Int := do ev.need fCommit; pure ev.commit

/-- Go: `Event.index`. -/
def Event.index_ (ev : Event) : EvalM Int := do ev.need fIndex; pure ev.index

/-- Go: `Event.entry`. -/
def Event.entry_ (ev : Event) : EvalM Entry := do ev.need fEntry; pure ev.entry

/-! ## Operations of `state.go` -/

/-- The role names (M 35-37; Go: `Follower`, `Candidate`, `Leader`). -/
def follower : Str := go!"follower"
def candidate : Str := go!"candidate"
def leader : Str := go!"leader"

/-- The configuration with the given servers (in any order), `Nil`, `PreVote` and `Snapshots`
(Go: `NewConfig`). -/
def newConfig (servers : List Str) (nilID : Str) (preVote snapshots : Bool) : Config :=
  { server := setOf servers, nil := nilID, preVote := preVote, snapshots := snapshots }

/-- The configuration of one of the binding's `.cfg` files, `none` for another name (Go:
`ConfigByName`). -/
def configByName (name : Str) : Option Config :=
  let three := [go!"raft1", go!"raft2", go!"raft3"]
  let five := [go!"raft1", go!"raft2", go!"raft3", go!"raft4", go!"raft5"]
  if name = go!"RaftBinding.cfg" then some (newConfig three [] true true)
  else if name = go!"RaftBinding5.cfg" then some (newConfig five [] true true)
  else if name = go!"RaftBindingNoPV.cfg" then some (newConfig three [] false true)
  else if name = go!"RaftBindingNoPV5.cfg" then some (newConfig five [] false true)
  else none

/-- The position of server `n` in `cfg.server`, `-1` if it is not a server (Go: `State.pos`). -/
def State.pos (s : State) (n : Str) : Int :=
  match s.cfg.server.idxOf? n with
  | some k => k
  | none => -1

/-- `pos` for an application `f[n]`: an error at a name that is not a server (Go: `State.idx`). -/
def State.idx (s : State) (n : Str) : EvalM Nat :=
  let k := s.pos n
  if k < 0 then evalError "a function on Server applied to a name that is not a server"
  else pure k.toNat

/-- Go: `State.clone`, a copy: the identity on values. -/
def State.clone (s : State) : State := s

/-- `[a EXCEPT ![k] = v]`, `a` itself for `k < 0` (a name that is not a server) (Go: `setInt`, ...). -/
def setAt {α : Type} (a : List α) (k : Int) (v : α) : List α := if k < 0 then a else a.set k.toNat v

/-- Go: `setInt`. -/
def setInt (a : List Int) (k : Int) (v : Int) : List Int := setAt a k v
/-- Go: `setBool`. -/
def setBool (a : List Bool) (k : Int) (v : Bool) : List Bool := setAt a k v
/-- Go: `setStr`. -/
def setStr (a : List Str) (k : Int) (v : Str) : List Str := setAt a k v
/-- Go: `setLog`. -/
def setLog (a : List (List Entry)) (k : Int) (v : List Entry) : List (List Entry) := setAt a k v
/-- Go: `setConfirmed`. -/
def setConfirmed (a : List Confirmed) (k : Int) (v : Confirmed) : List Confirmed := setAt a k v
/-- Go: `setUndo`. -/
def setUndo (a : List (Option Undo)) (k : Int) (v : Option Undo) : List (Option Undo) := setAt a k v
/-- Go: `setDone`. -/
def setDone (a : List (List DoneItem)) (k : Int) (v : List DoneItem) : List (List DoneItem) :=
  setAt a k v
/-- Go: `setPending`. -/
def setPending (a : List (Option Fact)) (k : Int) (v : Option Fact) : List (Option Fact) :=
  setAt a k v

/-- B 715-727 with M 77-95 `Init` (Go: `Init0`): every server a follower at term 1 with the
bootstrap configuration entry (M 82), no vote, nothing else. -/
def init0 (cfg : Config) : State :=
  let n := cfg.server.length
  let boot : List Entry := [{ term := 1, type := go!"config", value := cfg.nil }]
  { cfg, currentTerm := List.replicate n 1, voteTerm := List.replicate n 0,
    voteFor := List.replicate n cfg.nil, log := List.replicate n boot,
    snap := List.replicate n [], base := List.replicate n 0, role := List.replicate n follower,
    commitIndex := List.replicate n 0, lastApplied := List.replicate n 0,
    transfer := List.replicate n false, confirmed := List.replicate n {},
    msgs := [], votes := [], leaders := [], ledLog := [],
    i := 1, ready := [], undo := List.replicate n none, done := List.replicate n [],
    pending := List.replicate n none, chain := [], termLen := [], srvLen := List.replicate n 0,
    viol := [], tn := [], junk := List.replicate n 0 }

end HraftCheck
end EtcdGrove
end Perennial
