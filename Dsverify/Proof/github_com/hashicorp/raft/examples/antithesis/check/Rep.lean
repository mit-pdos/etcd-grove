/-
Lean-first (no Rocq counterpart).

# The hashicorp raft checker's Go values, related to the Lean transcription (#68 H1, 2026-11-29)

The checker's specs (`Dsverify/Spec/github_com/hashicorp/raft/examples/antithesis/check/`) relate the
Go transcription's values (package `check` of `examples/dsverify/hraft`, translated by Goose) to the
Lean transcription's (`Tla/`, namespace `HraftCheck`), as etcd's checker's
(`Proof/github_com/mit_pdos/etcd_grove/examples/raft/antithesis/check/Rep.lean`,
`notes/antithesis-check-design.md` §10.1). Everything the checker reads is read-only once built (a
stream's events and a configuration are never written; a `State` is never written once built: an
action builds its successor from copies, `state.go`), so every predicate here is persistent (`↦□`,
`↦*□`), but `stateOwn` (a successor being built) and the checker's `checkerOwn`.

Values are related field by field, the Lean's being the Go's: strings are `GoString`s on both sides
(`=`); an `int` is a `w64` read signed (`sint.Z`) against the Lean `Int`; a `uint32` bit set
(`Has`, `Bad`) is read unsigned (`uint.nat`) against the Lean `Nat`; a report is the Go's `Event` as it
is (every field, present or not: an absent field is the Go's zero, which the reader left there), so
`eventRO` is plain equality of the fields; a nil-or-pointer `*Undo`, `*Fact` is an `Option`.

The numeric budget (below, "The state's bounds") keeps the Go `int` arithmetic of `raft.go`,
`binding.go` and `check.go` from overflowing, as etcd's (§10.2), adapted to hraft's model (no
configuration changes; `done` counts, `termLen`, `srvLen`, `junk`, snapshots).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Base
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Tla.Check

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

open Iris Iris.BI

section types
variable [GooseExts]

/-- The Go package's types, by their short names. -/
abbrev G.Scalar := github_com.hashicorp.raft.examples.antithesis.check.Scalar
abbrev G.Req := github_com.hashicorp.raft.examples.antithesis.check.Req
abbrev G.Resp := github_com.hashicorp.raft.examples.antithesis.check.Resp
abbrev G.Entry := github_com.hashicorp.raft.examples.antithesis.check.Entry
abbrev G.Event := github_com.hashicorp.raft.examples.antithesis.check.Event
abbrev G.Config := github_com.hashicorp.raft.examples.antithesis.check.Config
abbrev G.Confirmed := github_com.hashicorp.raft.examples.antithesis.check.Confirmed
abbrev G.Undo := github_com.hashicorp.raft.examples.antithesis.check.Undo
abbrev G.State := github_com.hashicorp.raft.examples.antithesis.check.State
abbrev G.Fact := github_com.hashicorp.raft.examples.antithesis.check.Fact
abbrev G.VoteRec := github_com.hashicorp.raft.examples.antithesis.check.VoteRec
abbrev G.LeaderRec := github_com.hashicorp.raft.examples.antithesis.check.LeaderRec
abbrev G.TermLog := github_com.hashicorp.raft.examples.antithesis.check.TermLog
abbrev G.TermInt := github_com.hashicorp.raft.examples.antithesis.check.TermInt
abbrev G.DoneItem := github_com.hashicorp.raft.examples.antithesis.check.DoneItem
abbrev G.CommitRec := github_com.hashicorp.raft.examples.antithesis.check.CommitRec
abbrev G.Verdict := github_com.hashicorp.raft.examples.antithesis.check.Verdict
abbrev G.Note := github_com.hashicorp.raft.examples.antithesis.check.Note
abbrev G.Checker := github_com.hashicorp.raft.examples.antithesis.check.Checker

end types

/-! ## Bounds -/

/-- The bound on the stream's numbers and on its size (etcd's `numBound`: the closed statement's
step bound `n < 2^61`). A number of the stream is within it; the budget `b` of a state is below it, so
that a state's number (within `numBound + b`, below `2^62`) plus a stream's number or a length stays
within the Go `int`. -/
def numBound : Int := 2 ^ 61

/-- A number of the stream within `numBound`, either sign (the reader's numbers are 32-bit ones). -/
def numOk (x : Int) : Prop := -numBound < x ∧ x < numBound

/-- An entry list's terms within `numBound`. -/
def entriesOk (es : List Entry) : Prop := ∀ e ∈ es, numOk e.term

/-- A reported request's numbers within `numBound` (every field, present or not). -/
def Req.NumsOk (r : Req) : Prop :=
  numOk r.term ∧ numOk r.lastLogIndex ∧ numOk r.lastLogTerm ∧ numOk r.prevLogIndex ∧
  numOk r.prevLogTerm ∧ entriesOk r.entries ∧ numOk r.commit ∧ numOk r.index ∧ numOk r.lastTerm

/-- A report's numbers within `numBound` (every field, present or not). -/
def Event.NumsOk (ev : Event) : Prop :=
  numOk ev.term ∧ numOk ev.voteTerm ∧ numOk ev.lastIndex ∧ numOk ev.lastTerm ∧ numOk ev.snapIndex ∧
  numOk ev.snapTerm ∧ numOk ev.firstIndex ∧ numOk ev.value.int ∧ numOk ev.first ∧ entriesOk ev.entries ∧
  numOk ev.frm ∧ numOk ev.to ∧ ev.req.NumsOk ∧ numOk ev.resp.term ∧ numOk ev.commit ∧ numOk ev.index ∧
  numOk ev.entry.term

/-- A report's size: the entries it carries (its own and its request's). -/
def Event.size (ev : Event) : Nat := ev.entries.length + ev.req.entries.length

/-- A report's weight in the budget: its size (a log grows by at most the report's entries:
`LeaderAppend`), plus two (the lists that grow by at most one per report: `msgs`, `votes`,
`leaders`, `ledLog`'s terms, `done[k]`, `termLen`, `ready`, `tn`, `I`; and the numbers that grow by
one: a term `CurrentTerm[k]+1`, a count `C + 1`). -/
def Event.weight (ev : Event) : Nat := ev.size + 2

/-- **The stream's numbers and size within `numBound`** (`Run`'s premise for the Go `int`): every
number of every report, and one plus the reports' weights (the budget of `State.Within` once every
report is taken: one for `Init0`'s, then each report's `Event.weight`). -/
def Stream.Bounded (evs : List Event) : Prop :=
  ((1 + (evs.map Event.weight).sum : Nat) : Int) < numBound ∧ ∀ ev ∈ evs, ev.NumsOk

/-- The configuration's servers within `numBound` (`IsQuorum`'s `len(set)*2`, `SetAdd`'s
`len + 1`, the loops over `Cfg.Server`). -/
def Config.Bounded (cfg : Config) : Prop := (cfg.server.length : Int) < numBound

/-! ## The state's bounds

What keeps the Go `int` arithmetic of `raft.go`, `binding.go` and `check.go` from overflowing,
stated over the Lean state, so that every action's spec takes it as one premise and `Run`'s proof
carries it as its loop invariant (etcd's §10.2, "Bounds"). It is a **budget** `b`:
- every log (each server's `log` and `snap`, `chain`, `ledLog`'s, an announced write's `suffix` and
  `snap`, a fact's entries) is no longer than `b`, and an append fact of `msgs` describes a prefix of a
  log within it (`prevLogIndex + |entries| ≤ b`: `FromLed`'s `p + len(r.entries()) <= len(l)`, and
  `SnapReq`'s `prevLogIndex = 0`), so that `StoreEntries`'s new log (`prevLogIndex + |entries|` long)
  is within `b` too;
- every list that grows by at most one per report (`msgs`, at most `2 * b`; `votes`, `leaders`,
  `ledLog`'s terms, each `done[k]`, `termLen`, `ready`, `tn`, `viol`) is no longer than `b`;
- every number of the state is within `numBound + b` either sign (`numIn b`): a report's number
  (`numOk`), a length (`≤ b`), or one of them plus at most one per report (a term
  `CurrentTerm[k] + 1`, a count `C ± 1`): so below `2^62`, and one plus a length, or one minus a
  report's number, stays within the Go `int` (`m.PrevLogIndex + len(m.Entries)`,
  `ev.first() - m.PrevLogIndex`, `s.Base[k] + 1`, `0 - s.Junk[k]`).
Taking report `ev` raises `b` by `ev.weight`, so `Run`'s invariant after reports `evs` is
`State.Within (1 + (evs.map Event.weight).sum)`, kept below `numBound` by `Stream.Bounded`. Every bound
is local (each report adds to a list at most what it carries), so no law needs history. -/

/-- A number of a state within budget `b`: within `numBound + b`, either sign. -/
def numIn (b : Nat) (x : Int) : Prop := -(numBound + b) < x ∧ x < numBound + b

/-- A log within budget `b`: no longer than `b`, its terms `numIn b`. -/
def logWithin (b : Nat) (l : List Entry) : Prop :=
  l.length ≤ b ∧ ∀ e ∈ l, numIn b e.term

/-- A fact's numbers within budget `b`, and its entries a log within it (a fact of `pending` or of
`done`, which the binding builds from a report's request without checking it against a leader log). -/
def Fact.NumsIn (b : Nat) (f : Fact) : Prop :=
  numIn b f.term ∧ numIn b f.lastLogIndex ∧ numIn b f.lastLogTerm ∧ numIn b f.prevLogIndex ∧
  numIn b f.prevLogTerm ∧ logWithin b f.entries ∧ numIn b f.commit ∧ numIn b f.index

/-- A fact of `msgs` (or of an announced write's `msgs`) within budget `b`: its numbers and entries,
and the log prefix it describes (`prevLogIndex + |entries|`, zero for every shape but `append`) no
longer than `b`. -/
def Fact.Within (b : Nat) (f : Fact) : Prop :=
  f.NumsIn b ∧ f.prevLogIndex + f.entries.length ≤ b

/-- A function on terms to `Int`s within budget `b` (`termLen`): at most `b` terms, its terms and
values `numIn b`. -/
def termIntsWithin (b : Nat) (f : TermFn Int) : Prop :=
  f.length ≤ b ∧ ∀ p ∈ f, numIn b p.1 ∧ numIn b p.2

/-- An announced write within budget `b`: its numbers `numIn b`, its suffix and snapshot logs within
it, the log it restores (`SubSeq(log, 1, keep) \o suffix`, at most `keep` entries of the log, none for
`keep < 1`, then the suffix) no longer than `b`, its facts within it
(at most `2 * b`), its votes at most `b`. -/
def Undo.Within (b : Nat) (u : Undo) : Prop :=
  numIn b u.term ∧ numIn b u.voteTerm ∧ numIn b u.keep ∧ numIn b u.confirmed.term ∧
  numIn b u.confirmed.index ∧ numIn b u.base ∧ logWithin b u.suffix ∧ logWithin b u.snap ∧
  u.keep.toNat + u.suffix.length ≤ b ∧ u.msgs.length ≤ 2 * b ∧ (∀ f ∈ u.msgs, f.Within b) ∧
  u.votes.length ≤ b ∧ (∀ v ∈ u.votes, numIn b v.term)

/-- **A state within budget `b`** (`Run`'s invariant: the section comment above). `viol.length ≤ b`:
a state the checker goes on from breaks no invariant, so its `viol` is empty. Twenty-nine parts
(`Within/Parts.lean` names them). -/
def State.Within (b : Nat) (s : State) : Prop :=
  Config.Bounded s.cfg ∧ 1 ≤ s.i ∧ s.i ≤ b ∧
  (∀ x ∈ s.currentTerm, numIn b x) ∧ (∀ x ∈ s.voteTerm, numIn b x) ∧ (∀ x ∈ s.base, numIn b x) ∧
  (∀ x ∈ s.commitIndex, numIn b x) ∧ (∀ x ∈ s.lastApplied, numIn b x) ∧
  (∀ c ∈ s.confirmed, numIn b c.term ∧ numIn b c.index) ∧
  (∀ l ∈ s.log, logWithin b l) ∧ (∀ l ∈ s.snap, logWithin b l) ∧
  s.msgs.length ≤ 2 * b ∧ (∀ f ∈ s.msgs, f.Within b) ∧
  s.votes.length ≤ b ∧ (∀ v ∈ s.votes, numIn b v.term) ∧
  s.leaders.length ≤ b ∧ (∀ l ∈ s.leaders, numIn b l.term) ∧
  s.ledLog.length ≤ b ∧ (∀ p ∈ s.ledLog, numIn b p.1 ∧ logWithin b p.2) ∧
  s.ready.length ≤ b ∧
  (∀ o ∈ s.undo, ∀ u, o = some u → u.Within b) ∧
  (∀ d ∈ s.done, d.length ≤ b ∧ ∀ it ∈ d, it.m.NumsIn b ∧ numIn b it.c) ∧
  (∀ o ∈ s.pending, ∀ f, o = some f → f.NumsIn b) ∧
  logWithin b s.chain ∧ termIntsWithin b s.termLen ∧ (∀ x ∈ s.srvLen, numIn b x) ∧
  s.viol.length ≤ b ∧ s.tn.length ≤ b ∧ (∀ x ∈ s.junk, numIn b x)

/-- **A state within some budget below `numBound`** (what `GC`, `GCDue`, `End` need). -/
def State.Bounded (s : State) : Prop :=
  ∃ b : Nat, (b : Int) < numBound ∧ s.Within b

/-- **A state and the report it takes, within budget** (every action's premise, `ActionSpec`; and
`Step`'s): the state within `b`, the report's numbers within `numBound`, and room for the report:
`b + ev.weight` below `numBound`. -/
def State.BoundedFor (s : State) (ev : Event) : Prop :=
  ∃ b : Nat, s.Within b ∧ ev.NumsOk ∧ ((b + ev.weight : Nat) : Int) < numBound

/-! ### The budget's laws (statements; each proved by the one who proves the function, in
`Within/<Name>.lean`, a defs module importing `Rep`, `Within/Laws`)

`Run`'s invariant is `State.Within` (with `checkerOwn`'s count of `GC` steps, below); each action of
`Bind` keeps it, its budget raised by the report's weight (an action never writes `viol`, which only
`Track` does, so no premise on it), and so does `Step`, unless the step breaks an invariant (`viol`
not empty: `Run` stops there, and `viol` is the one list the budget does not bound by the reports). -/

/-- **An action of `Bind` keeps the state within budget** (`State.<act>_within : ActionWithin
State.<act>`, for `boot`, `stableSet`, `logStore`, `logDelete`, `role_`, `send`, `reply`, `fsmApply`,
`snapStore`). -/
abbrev ActionWithin (act : State → Str → Event → EvalM (Option State)) : Prop :=
  ∀ (s : State) (n : Str) (ev : Event) (b : Nat) (s' : State),
    s.Within b → ev.NumsOk → ((b + ev.weight : Nat) : Int) < numBound →
    act s n ev = .ok (some s') → s'.Within (b + ev.weight)

/-- **`Return` keeps the state within budget** (`State.return_within`). -/
abbrev ReturnWithin : Prop :=
  ∀ (s : State) (ev : Event) (b : Nat) (s' : State),
    s.Within b → ev.NumsOk → ((b + ev.weight : Nat) : Int) < numBound →
    s.return_ ev = .ok (some s') → s'.Within (b + ev.weight)

/-- **`Bind` keeps the state within budget** (`State.bind_within`, from the actions'). -/
abbrev BindWithin : Prop :=
  ∀ (s : State) (ev : Event) (b : Nat) (s' : State),
    s.Within b → ev.NumsOk → ((b + ev.weight : Nat) : Int) < numBound →
    s.bind ev = .ok (some s') → s'.Within (b + ev.weight)

/-- **`Replied` keeps the successor within budget** (`State.replied_within`): `done'` one item or
count more than `s`'s, `pending'` a fact of the report or of `s`. -/
abbrev RepliedWithin : Prop :=
  ∀ (s ns : State) (ev : Event) (b : Nat) (out : State),
    s.Within b → ns.Within (b + ev.weight) → ev.NumsOk → ((b + ev.weight : Nat) : Int) < numBound →
    s.replied ns ev = .ok out → out.Within (b + ev.weight)

/-- **`Track` keeps the successor within budget** (`State.track_within`), where it breaks no
property: `chain'` a prefix of a successor's log, `termLen'` one term more than `s`'s. -/
abbrev TrackWithin : Prop :=
  ∀ (s ns : State) (n : Str) (ev : Event) (b : Nat) (out : State),
    s.Within b → ns.Within (b + ev.weight) → ev.NumsOk → ((b + ev.weight : Nat) : Int) < numBound →
    s.track ns n ev = .ok out → out.viol = [] → out.Within (b + ev.weight)

/-- **`Step` keeps the state within budget** (`State.step_within`, from `bind_within`,
`replied_within`, `track_within`): `tn` one name more, `I` one more. -/
abbrev StepWithin : Prop :=
  ∀ (s : State) (ev : Event) (b : Nat) (s' : State) (notes : SSet),
    s.Within b → ev.NumsOk → ((b + ev.weight : Nat) : Int) < numBound →
    s.step ev = .ok (some (s', notes)) → s'.viol = [] → s'.Within (b + ev.weight)

/-- **`GC` keeps the state within budget** (`State.gc_within`): it only removes. -/
abbrev GCWithin : Prop :=
  ∀ (s s' : State) (b : Nat), s.Within b → s.gc = .ok s' → s'.Within b

/-- **`Init0` is within budget one** (`init0_within`). -/
abbrev Init0Within : Prop :=
  ∀ (cfg : Config), Config.Bounded cfg → (init0 cfg).Within 1

/-- **A due `GC` removes a fact or a term** (`State.gc_shrinks`): `Checker`'s count of `GC` steps
(`c.GCs++`, which `checkerOwn` bounds by `2 * s.i` less the facts and terms held) stays within the
Go `int`; also why `gcFuel` suffices. -/
abbrev GCShrinks : Prop :=
  ∀ (s s' : State), s.gcDue = .ok true → s.gc = .ok s' →
    s'.msgs.length + s'.ledLog.length < s.msgs.length + s.ledLog.length

/-- **A step adds at most two facts and terms** (`State.step_growth`: one fact of `msgs`, one term
of `ledLog`, at most), for `checkerOwn`'s count of `GC` steps. -/
abbrev StepGrowth : Prop :=
  ∀ (s : State) (ev : Event) (s' : State) (notes : SSet),
    s.step ev = .ok (some (s', notes)) →
    s'.msgs.length + s'.ledLog.length ≤ s.msgs.length + s.ledLog.length + 2

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.check.Assumptions]

/-! ## Strings, numbers, entries -/

/-- A Go `[]string` (a `Set` among them) holding `xs`. -/
def strsRO (sl : GoSlice) (xs : List Str) : IProp GF := iprop(sl ↦*□ xs)

/-- A Go `[]int` holding `xs`. -/
def intsRO (sl : GoSlice) (xs : List Int) : IProp GF :=
  iprop(∃ ws : List w64, sl ↦*□ ws ∗ ⌜ws.map sint.Z = xs⌝)

/-- A Go `[]bool` holding `xs`. -/
def boolsRO (sl : GoSlice) (xs : List Bool) : IProp GF := iprop(sl ↦*□ xs)

/-- A Go `Entry` holding `x` (a value: no slice in it). -/
def entryRel (g : G.Entry) (x : Entry) : Prop :=
  sint.Z g.Term' = x.term ∧ g.Type' = x.type ∧ g.Value' = x.value

/-- A Go `[]Entry` holding `l`. -/
def logRO (sl : GoSlice) (l : List Entry) : IProp GF :=
  iprop(∃ es : List G.Entry, sl ↦*□ es ∗ ⌜List.Forall₂ entryRel es l⌝)

/-- A Go `[][]Entry` holding `ls`. -/
def logsRO (sl : GoSlice) (ls : List (List Entry)) : IProp GF :=
  iprop(∃ gs : List GoSlice, sl ↦*□ gs ∗ [∗list] g;l ∈ gs;ls, logRO g l)

/-! ## Reports and the configuration -/

/-- A Go `Scalar` holding `v`. -/
def scalarRel (g : G.Scalar) (v : Scalar) : Prop :=
  g.IsStr' = v.isStr ∧ g.Str' = v.str ∧ sint.Z g.Int' = v.int

/-- A Go `Req` (a value) holding `r`, its bit sets read unsigned. -/
def reqRO (g : G.Req) (r : Req) : IProp GF :=
  iprop(⌜uint.nat g.Has' = r.has ∧ uint.nat g.Bad' = r.bad ∧ sint.Z g.Term' = r.term ∧
      sint.Z g.LastLogIndex' = r.lastLogIndex ∧ sint.Z g.LastLogTerm' = r.lastLogTerm ∧
      sint.Z g.PrevLogIndex' = r.prevLogIndex ∧ sint.Z g.PrevLogTerm' = r.prevLogTerm ∧
      sint.Z g.Commit' = r.commit ∧ sint.Z g.Index' = r.index ∧ sint.Z g.LastTerm' = r.lastTerm⌝ ∗
    logRO g.Entries' r.entries)

/-- A Go `*Req` holding `r` (`ev.req()`'s `&ev.Req`, `SnapReq`'s result). -/
def reqPtrRO (p : Loc) (r : Req) : IProp GF :=
  iprop(∃ g : G.Req, p ↦□ g ∗ reqRO g r)

/-- A Go `Resp` holding `r`. -/
def respRel (g : G.Resp) (r : Resp) : Prop :=
  uint.nat g.Has' = r.has ∧ uint.nat g.Bad' = r.bad ∧ g.Granted' = r.granted ∧
  g.Success' = r.success ∧ sint.Z g.Term' = r.term

/-- A Go `Event`'s fields but its slices and its request, holding `ev`'s. -/
def eventRel (g : G.Event) (ev : Event) : Prop :=
  uint.nat g.Has' = ev.has ∧ uint.nat g.Bad' = ev.bad ∧ g.E' = ev.e ∧ g.Node' = ev.node ∧
  sint.Z g.Term' = ev.term ∧ sint.Z g.VoteTerm' = ev.voteTerm ∧ g.VoteFor' = ev.voteFor ∧
  sint.Z g.LastIndex' = ev.lastIndex ∧ sint.Z g.LastTerm' = ev.lastTerm ∧
  sint.Z g.SnapIndex' = ev.snapIndex ∧ sint.Z g.SnapTerm' = ev.snapTerm ∧
  sint.Z g.FirstIndex' = ev.firstIndex ∧ g.Key' = ev.key ∧ scalarRel g.Value' ev.value ∧
  sint.Z g.First' = ev.first ∧ sint.Z g.From' = ev.frm ∧ sint.Z g.To' = ev.to ∧ g.Role' = ev.role ∧
  g.Kind' = ev.kind ∧ g.Peer' = ev.peer ∧ g.Src' = ev.src ∧ respRel g.Resp' ev.resp ∧
  sint.Z g.Commit' = ev.commit ∧ sint.Z g.Index' = ev.index ∧ entryRel g.Entry' ev.entry

/-- A Go `*Event` holding `ev`. -/
def eventRO (p : Loc) (ev : Event) : IProp GF :=
  iprop(∃ g : G.Event, p ↦□ g ∗ ⌜eventRel g ev⌝ ∗ logRO g.Entries' ev.entries ∗ reqRO g.Req' ev.req)

/-- A Go `[]*Event` holding the stream `evs`. -/
def eventsRO (sl : GoSlice) (evs : List Event) : IProp GF :=
  iprop(∃ ps : List Loc, sl ↦*□ ps ∗ [∗list] p;ev ∈ ps;evs, eventRO p ev)

/-- A Go `*Config` holding `cfg`. -/
def configRO (p : Loc) (cfg : Config) : IProp GF :=
  iprop(∃ g : G.Config, p ↦□ g ∗ strsRO g.Server' cfg.server ∗
    ⌜g.Nil' = cfg.nil ∧ g.PreVote' = cfg.preVote ∧ g.Snapshots' = cfg.snapshots⌝)

/-! ## Facts, records, functions on terms -/

/-- A Go `Fact`'s fields but its entries, holding `f`'s. -/
def factRel (g : G.Fact) (f : Fact) : Prop :=
  g.Type' = f.type ∧ g.Src' = f.src ∧ g.Dst' = f.dst ∧ sint.Z g.Term' = f.term ∧
  sint.Z g.LastLogIndex' = f.lastLogIndex ∧ sint.Z g.LastLogTerm' = f.lastLogTerm ∧
  sint.Z g.PrevLogIndex' = f.prevLogIndex ∧ sint.Z g.PrevLogTerm' = f.prevLogTerm ∧
  sint.Z g.Commit' = f.commit ∧ sint.Z g.Index' = f.index

/-- A Go `Fact` (a value) holding `f`. -/
def factRO (g : G.Fact) (f : Fact) : IProp GF :=
  iprop(⌜factRel g f⌝ ∗ logRO g.Entries' f.entries)

/-- A Go `[]Fact` holding `fs`. -/
def factsRO (sl : GoSlice) (fs : List Fact) : IProp GF :=
  iprop(∃ gs : List G.Fact, sl ↦*□ gs ∗ [∗list] g;f ∈ gs;fs, factRO g f)

/-- A Go `*Fact` holding `o` (`pending[n]`): nil for `none` (`<<>>`). -/
def factPtrRO (p : Loc) (o : Option Fact) : IProp GF :=
  match o with
  | none => iprop(⌜p = null⌝)
  | some f => iprop(∃ g : G.Fact, p ↦□ g ∗ factRO g f)

/-- A Go `[]*Fact` holding `ps` (`pending`). -/
def pendingRO (sl : GoSlice) (ps : List (Option Fact)) : IProp GF :=
  iprop(∃ ls : List Loc, sl ↦*□ ls ∗ [∗list] p;o ∈ ls;ps, factPtrRO p o)

/-- A Go `VoteRec` holding `v`. -/
def voteRel (g : G.VoteRec) (v : VoteRec) : Prop :=
  g.Voter' = v.voter ∧ sint.Z g.Term' = v.term ∧ g.Cand' = v.cand

/-- A Go `[]VoteRec` holding `vs`. -/
def votesRO (sl : GoSlice) (vs : List VoteRec) : IProp GF :=
  iprop(∃ gs : List G.VoteRec, sl ↦*□ gs ∗ ⌜List.Forall₂ voteRel gs vs⌝)

/-- A Go `LeaderRec` holding `l`. -/
def leaderRel (g : G.LeaderRec) (l : LeaderRec) : Prop := g.Server' = l.server ∧ sint.Z g.Term' = l.term

/-- A Go `[]LeaderRec` holding `ls`. -/
def leadersRO (sl : GoSlice) (ls : List LeaderRec) : IProp GF :=
  iprop(∃ gs : List G.LeaderRec, sl ↦*□ gs ∗ ⌜List.Forall₂ leaderRel gs ls⌝)

/-- A Go `Confirmed` holding `c`. -/
def confirmedRel (g : G.Confirmed) (c : Confirmed) : Prop := sint.Z g.Term' = c.term ∧ sint.Z g.Index' = c.index

/-- A Go `[]Confirmed` holding `cs`. -/
def confirmedsRO (sl : GoSlice) (cs : List Confirmed) : IProp GF :=
  iprop(∃ gs : List G.Confirmed, sl ↦*□ gs ∗ ⌜List.Forall₂ confirmedRel gs cs⌝)

/-- A Go `TermLogs` holding `f` (`ledLog`). -/
def termLogsRO (sl : GoSlice) (f : TermFn (List Entry)) : IProp GF :=
  iprop(∃ gs : List G.TermLog, sl ↦*□ gs ∗ [∗list] g;p ∈ gs;f, ⌜sint.Z g.T' = p.1⌝ ∗ logRO g.L' p.2)

/-- A Go `TermInt` holding `p`. -/
def termIntRel (g : G.TermInt) (p : Int × Int) : Prop := sint.Z g.T' = p.1 ∧ sint.Z g.V' = p.2

/-- A Go `TermInts` holding `f` (`termLen`). -/
def termIntsRO (sl : GoSlice) (f : TermFn Int) : IProp GF :=
  iprop(∃ gs : List G.TermInt, sl ↦*□ gs ∗ ⌜List.Forall₂ termIntRel gs f⌝)

/-- A Go `DoneItem` (a value) holding `d`. -/
def doneItemRO (g : G.DoneItem) (d : DoneItem) : IProp GF :=
  iprop(factRO g.M' d.m ∗ ⌜sint.Z g.C' = d.c⌝)

/-- A Go `[]DoneItem` holding `ds` (`done[n]`). -/
def doneItemsRO (sl : GoSlice) (ds : List DoneItem) : IProp GF :=
  iprop(∃ gs : List G.DoneItem, sl ↦*□ gs ∗ [∗list] g;d ∈ gs;ds, doneItemRO g d)

/-- A Go `[][]DoneItem` holding `dss` (`done`). -/
def doneRO (sl : GoSlice) (dss : List (List DoneItem)) : IProp GF :=
  iprop(∃ gs : List GoSlice, sl ↦*□ gs ∗ [∗list] g;ds ∈ gs;dss, doneItemsRO g ds)

/-- A Go `*Undo` holding `o` (`undo[n]`, `Pre`'s result): nil for `none` (`NoWrite`). -/
def undoRO (p : Loc) (o : Option Undo) : IProp GF :=
  match o with
  | none => iprop(⌜p = null⌝)
  | some u => iprop(∃ g : G.Undo, p ↦□ g ∗
      ⌜sint.Z g.Term' = u.term ∧ sint.Z g.VoteTerm' = u.voteTerm ∧ g.VoteFor' = u.voteFor ∧
        sint.Z g.Keep' = u.keep ∧ confirmedRel g.Confirmed' u.confirmed ∧ sint.Z g.Base' = u.base⌝ ∗
      logRO g.Suffix' u.suffix ∗ logRO g.Snap' u.snap ∗ factsRO g.Msgs' u.msgs ∗ votesRO g.Votes' u.votes)

/-- A Go `[]*Undo` holding `us` (`undo`). -/
def undosRO (sl : GoSlice) (us : List (Option Undo)) : IProp GF :=
  iprop(∃ ps : List Loc, sl ↦*□ ps ∗ [∗list] p;u ∈ ps;us, undoRO p u)

/-! ## States (`state.go`; the laws to read and build them: `StateLaws.lean`) -/

/-- The shape of a state: every function on `Server` (a per-server list) has one entry per server
(the Go indexes its slices by `idx`'s positions). Every state the checker builds has it (`init0`, and
every successor, which `List.set`s these lists). Sixteen lists (`StateLaws.lean`'s
`State.Wf.len_<f>`). -/
def State.Wf (s : State) : Prop :=
  s.currentTerm.length = s.cfg.server.length ∧ s.voteTerm.length = s.cfg.server.length ∧
  s.voteFor.length = s.cfg.server.length ∧ s.log.length = s.cfg.server.length ∧
  s.snap.length = s.cfg.server.length ∧ s.base.length = s.cfg.server.length ∧
  s.role.length = s.cfg.server.length ∧ s.commitIndex.length = s.cfg.server.length ∧
  s.lastApplied.length = s.cfg.server.length ∧ s.transfer.length = s.cfg.server.length ∧
  s.confirmed.length = s.cfg.server.length ∧ s.undo.length = s.cfg.server.length ∧
  s.done.length = s.cfg.server.length ∧ s.pending.length = s.cfg.server.length ∧
  s.srvLen.length = s.cfg.server.length ∧ s.junk.length = s.cfg.server.length

/-- A Go `State` value `g` holding `s`: each field (named `H<Field>`, for `iNamed`) holds the Lean
state's variable, and the state has its shape (`State.Wf`). Persistent: what a state's fields point
to is never written. -/
def stateFields (g : G.State) (s : State) : IProp GF :=
  iprop("HCfg" ∷ configRO g.Cfg' s.cfg ∗
    "HCurrentTerm" ∷ intsRO g.CurrentTerm' s.currentTerm ∗ "HVoteTerm" ∷ intsRO g.VoteTerm' s.voteTerm ∗
    "HVoteFor" ∷ strsRO g.VoteFor' s.voteFor ∗ "HLog" ∷ logsRO g.Log' s.log ∗
    "HSnap" ∷ logsRO g.Snap' s.snap ∗ "HBase" ∷ intsRO g.Base' s.base ∗
    "HRole" ∷ strsRO g.Role' s.role ∗ "HCommitIndex" ∷ intsRO g.CommitIndex' s.commitIndex ∗
    "HLastApplied" ∷ intsRO g.LastApplied' s.lastApplied ∗ "HTransfer" ∷ boolsRO g.Transfer' s.transfer ∗
    "HConfirmed" ∷ confirmedsRO g.Confirmed' s.confirmed ∗
    "HMsgs" ∷ factsRO g.Msgs' s.msgs ∗ "HVotes" ∷ votesRO g.Votes' s.votes ∗
    "HLeaders" ∷ leadersRO g.Leaders' s.leaders ∗ "HLedLog" ∷ termLogsRO g.LedLog' s.ledLog ∗
    "%HI" ∷ ⌜sint.Z g.I' = s.i⌝ ∗ "HReady" ∷ strsRO g.Ready' s.ready ∗
    "HUndo" ∷ undosRO g.Undo' s.undo ∗ "HDone" ∷ doneRO g.Done' s.done ∗
    "HPending" ∷ pendingRO g.Pending' s.pending ∗ "HChain" ∷ logRO g.Chain' s.chain ∗
    "HTermLen" ∷ termIntsRO g.TermLen' s.termLen ∗ "HSrvLen" ∷ intsRO g.SrvLen' s.srvLen ∗
    "HViol" ∷ strsRO g.Viol' s.viol ∗ "HTn" ∷ strsRO g.Tn' s.tn ∗ "HJunk" ∷ intsRO g.Junk' s.junk ∗
    "%HWf" ∷ ⌜s.Wf⌝)

/-- A Go `*State` holding `s`, read-only (a state is never written once built: `Run`'s states, an
action's argument). -/
def stateRO (p : Loc) (s : State) : IProp GF :=
  iprop(∃ g : G.State, "Hp" ∷ p ↦□ g ∗ "Hf" ∷ stateFields g s)

/-- A Go `*State` holding `s`, the struct owned (a successor being built: `clone`'s result, whose
fields an action then sets; `Step` sets `Tn`, `Junk`, `I`). Frozen into `stateRO` by
`stateOwn_persist`. -/
def stateOwn (p : Loc) (s : State) : IProp GF :=
  iprop(∃ g : G.State, "Hp" ∷ p ↦ g ∗ "Hf" ∷ stateFields g s)

/-- An action's result `(ns, ok)` (Go: `(*State, bool)`) holding the Lean action's `Option State`:
`none` (the TLA+ action is false) is `ok = false`, `some s` an owned successor holding `s`. -/
def succOwn (q : Loc) (ok : Bool) : Option State → IProp GF
  | none => iprop(⌜ok = false⌝)
  | some s => iprop(⌜ok = true⌝ ∗ stateOwn q s)

/-! ## Actions -/

/-- **The spec of an action of `Bind`** (`binding.go`'s `Boot`, `StableSet`, `LogStore`,
`LogDelete`, `Role_`, `Send`, `Reply`, `FsmApply`, `SnapStore`: `s.<name>(n, ev)`) on a read-only
state, a node name and a report, where the Lean action `act` evaluates (to `o`): `act`'s successor,
owned (`Step` then sets `Tn`, `Junk`, `I` on what `Replied` and `Track` build from it), or
`ok = false` where `act` gives `none`. Where `act` errs the Go panics (an `EvalError` or a
`NondetError`), which the premise excludes; `State.BoundedFor s ev` keeps its arithmetic from
overflowing (one premise for every action, so that `Bind` dispatches to each with its own). `n` is
any string (`Bind` passes `ev.node()`; an action applies `idx` to it where the TLA+ applies a
function to it). -/
abbrev ActionSpec (name : GoString) (act : State → Str → Event → EvalM (Option State)) : Prop :=
  ∀ (p : Loc) (s : State) (n : Str) (e : Loc) (ev : Event) (o : Option State),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      stateRO p s ∗ eventRO e ev ∗ ⌜s.BoundedFor ev ∧ act s n ev = .ok o⌝ }}
    (App (App (Val (p @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.State.ty
      @!! name)) (Val #n)) (Val #e))
  {{ (q : Loc) (ok : Bool), RET (PairV #q #ok); succOwn q ok o }}

/-- **The spec of a node action of `raft.go`** (`s.<name>(k)` returning `(*State, bool)`:
`SendPreVote`, `TimeoutNow`, `StartElection`, `SetVoteTerm`, `BecomeLeader`): on a read-only state
within some budget below `numBound` (`CurrentTerm[k]+1`) and a server's position `k`, `act`'s
successor, owned, or `ok = false`. The node actions with more arguments (`AdoptTerm`, `SetVoteFor`,
`SendTimeoutNow`, `LeaderAppend`, `DeleteSuffix`, `StoreEntries`, `CompactLog`, `InstallSnapshot`)
have specs of their own, of the same shape. -/
abbrev NodeActionSpec (name : GoString) (act : State → Nat → Option State) : Prop :=
  ∀ (p : Loc) (s : State) (k : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      stateRO p s ∗ ⌜0 ≤ sint.Z k ∧ sint.Z k < s.cfg.server.length ∧ s.Bounded⌝ }}
    (App (Val (p @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.State.ty
      @!! name)) (Val #k))
  {{ (q : Loc) (ok : Bool), RET (PairV #q #ok); succOwn q ok (act s (sint.nat k)) }}

/-- **The spec of a node step of `raft.go`** (`s.<name>(k)` returning `*State`: `BecomeCandidate`,
`BecomeFollower`, `Restart`): `step`'s successor, owned. -/
abbrev NodeStepSpec (name : GoString) (step : State → Nat → State) : Prop :=
  ∀ (p : Loc) (s : State) (k : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      stateRO p s ∗ ⌜0 ≤ sint.Z k ∧ sint.Z k < s.cfg.server.length⌝ }}
    (App (Val (p @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.State.ty
      @!! name)) (Val #k))
  {{ (q : Loc), RET #q; stateOwn q (step s (sint.nat k)) }}

/-! ## Verdicts and the checker (`check.go`) -/

/-- The Go `Kind` of a verdict's kind (`Accepted` .. `Error`, `iota`'s). -/
def kindW : Kind → w64
  | .accepted => W64 0 | .rejected => W64 1 | .violated => W64 2 | .error => W64 3

/-- A Go `Verdict` holding `v` (`Err` empty: `Run` never sets it). -/
def verdictRO (r : G.Verdict) (v : Verdict) : IProp GF :=
  iprop(⌜r.Kind' = kindW v.kind ∧ sint.Z r.K' = v.k ∧ r.Err' = []⌝ ∗ strsRO r.Names' v.names)

/-- A Go `*Checker` holding `c`, owned (`Next` writes it): its state read-only, its verdict, no
notes kept (`Run`'s checker), and its count of `GC` steps (bookkeeping the Lean `Checker` leaves
out) bounded: with the facts and terms its state holds, at most `2 * s.i` (each step adds at most
two, `StepGrowth`, and `I` one; each `GC` step removes one, `GCShrinks`), so that `c.GCs++` stays
within the Go `int`. -/
def checkerOwn (p : Loc) (c : Checker) : IProp GF :=
  iprop(∃ g : G.Checker, p ↦ g ∗ stateRO g.State' c.state ∗ verdictRO g.Verdict' c.verdict ∗
    ⌜g.Done' = c.done ∧ g.KeepNotes' = false ∧ 0 ≤ sint.Z g.GCs' ∧
      sint.Z g.GCs' + c.state.msgs.length + c.state.ledLog.length ≤ 2 * c.state.i⌝)

/-! ## Persistence -/

instance strsRO_persistent (sl : GoSlice) (xs : List Str) : Persistent (strsRO (GF := GF) sl xs) := by
  unfold strsRO; infer_instance

instance intsRO_persistent (sl : GoSlice) (xs : List Int) : Persistent (intsRO (GF := GF) sl xs) := by
  unfold intsRO; infer_instance

instance boolsRO_persistent (sl : GoSlice) (xs : List Bool) : Persistent (boolsRO (GF := GF) sl xs) := by
  unfold boolsRO; infer_instance

instance logRO_persistent (sl : GoSlice) (l : List Entry) : Persistent (logRO (GF := GF) sl l) := by
  unfold logRO; infer_instance

instance logsRO_persistent (sl : GoSlice) (ls : List (List Entry)) : Persistent (logsRO (GF := GF) sl ls) := by
  unfold logsRO; infer_instance

instance reqRO_persistent (g : G.Req) (r : Req) : Persistent (reqRO (GF := GF) g r) := by
  unfold reqRO; infer_instance

instance reqPtrRO_persistent (p : Loc) (r : Req) : Persistent (reqPtrRO (GF := GF) p r) := by
  unfold reqPtrRO; infer_instance

instance eventRO_persistent (p : Loc) (ev : Event) : Persistent (eventRO (GF := GF) p ev) := by
  unfold eventRO; infer_instance

instance eventsRO_persistent (sl : GoSlice) (evs : List Event) : Persistent (eventsRO (GF := GF) sl evs) := by
  unfold eventsRO; infer_instance

instance configRO_persistent (p : Loc) (cfg : Config) : Persistent (configRO (GF := GF) p cfg) := by
  unfold configRO; infer_instance

instance factRO_persistent (g : G.Fact) (f : Fact) : Persistent (factRO (GF := GF) g f) := by
  unfold factRO; infer_instance

instance factsRO_persistent (sl : GoSlice) (fs : List Fact) : Persistent (factsRO (GF := GF) sl fs) := by
  unfold factsRO; infer_instance

instance factPtrRO_persistent (p : Loc) (o : Option Fact) : Persistent (factPtrRO (GF := GF) p o) := by
  cases o <;> unfold factPtrRO <;> infer_instance

instance pendingRO_persistent (sl : GoSlice) (ps : List (Option Fact)) : Persistent (pendingRO (GF := GF) sl ps) := by
  unfold pendingRO; infer_instance

instance votesRO_persistent (sl : GoSlice) (vs : List VoteRec) : Persistent (votesRO (GF := GF) sl vs) := by
  unfold votesRO; infer_instance

instance leadersRO_persistent (sl : GoSlice) (ls : List LeaderRec) : Persistent (leadersRO (GF := GF) sl ls) := by
  unfold leadersRO; infer_instance

instance confirmedsRO_persistent (sl : GoSlice) (cs : List Confirmed) : Persistent (confirmedsRO (GF := GF) sl cs) := by
  unfold confirmedsRO; infer_instance

instance termLogsRO_persistent (sl : GoSlice) (f : TermFn (List Entry)) : Persistent (termLogsRO (GF := GF) sl f) := by
  unfold termLogsRO; infer_instance

instance termIntsRO_persistent (sl : GoSlice) (f : TermFn Int) : Persistent (termIntsRO (GF := GF) sl f) := by
  unfold termIntsRO; infer_instance

instance doneItemRO_persistent (g : G.DoneItem) (d : DoneItem) : Persistent (doneItemRO (GF := GF) g d) := by
  unfold doneItemRO; infer_instance

instance doneItemsRO_persistent (sl : GoSlice) (ds : List DoneItem) : Persistent (doneItemsRO (GF := GF) sl ds) := by
  unfold doneItemsRO; infer_instance

instance doneRO_persistent (sl : GoSlice) (dss : List (List DoneItem)) : Persistent (doneRO (GF := GF) sl dss) := by
  unfold doneRO; infer_instance

instance undoRO_persistent (p : Loc) (o : Option Undo) : Persistent (undoRO (GF := GF) p o) := by
  cases o <;> unfold undoRO <;> infer_instance

instance undosRO_persistent (sl : GoSlice) (us : List (Option Undo)) : Persistent (undosRO (GF := GF) sl us) := by
  unfold undosRO; infer_instance

instance stateFields_persistent (g : G.State) (st : State) : Persistent (stateFields (GF := GF) g st) := by
  unfold stateFields; infer_instance

instance stateRO_persistent (p : Loc) (st : State) : Persistent (stateRO (GF := GF) p st) := by
  unfold stateRO; infer_instance

instance verdictRO_persistent (r : G.Verdict) (v : Verdict) : Persistent (verdictRO (GF := GF) r v) := by
  unfold verdictRO; infer_instance

/-! ## Sub-slices -/

/-- A log's sub-slice `sl[lo:hi]` holds the log's elements `[lo, hi)` (`SubSeq`'s `s[m-1 : n]`). -/
theorem logRO_subslice (sl : GoSlice) (l : List Entry) (lo hi : w64)
    (hb : 0 ≤ sint.Z lo ∧ sint.Z lo ≤ sint.Z hi ∧ sint.Z hi ≤ sint.Z sl.len) :
    logRO (GF := GF) sl l ⊢
      logRO (slice.slice sl G.Entry lo hi) (subslice (sint.nat lo) (sint.nat hi) l) := by
  unfold logRO
  iintro ⟨%es, #Hes, %HR⟩
  icases (ownSlice_slice lo hi sl _ es hb).1 $$ Hes with ⟨-, #H2, -⟩
  iexists (subslice (sint.nat lo) (sint.nat hi) es)
  isplitl
  · iexact H2
  ipureintro
  unfold subslice
  exact (HR.take _).drop _

end defs

end HraftCheck
end EtcdGrove
end Perennial
