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

end HraftCheck
end EtcdGrove
end Perennial
