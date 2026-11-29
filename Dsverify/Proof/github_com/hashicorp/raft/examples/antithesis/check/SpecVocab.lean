/-
Lean-first (no Rocq counterpart).

# The hashicorp raft checker's specs' vocabulary beyond `Rep.lean` (#68 H1 W0, 2026-11-29)

What the specs of `Dsverify/Spec/github_com/hashicorp/raft/examples/antithesis/check/` need that
`Rep.lean` (the representation predicates and the budget) does not give: the representation of the
binding's and the check's own Go values (`CommitRec`, `Verdict`, `Checker`, a nil-or-`*Config`, a
written `*Undo`), over the Lean transcription's `Tla/Binding.lean` and `Tla/Check.lean`, which
`Rep.lean` does not import; and `bigOk`, the bound of a number of the state for the specs of the
operators that add one to it.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Rep
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Tla.Check

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

open Iris Iris.BI

/-- A number well within the Go `int` (a state's, within `numBound + b < 2^62`): one plus it, or
it minus a report's number, does not overflow (etcd's `bigOk`). -/
def bigOk (x : Int) : Prop := -2 ^ 62 < x ∧ x < 2 ^ 62

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.check.Assumptions]

/-- A Go `CommitRec` (a value) holding `r` (`LedRec`'s, `CommitRecOf`'s result). -/
def commitRecRel (g : G.CommitRec) (r : CommitRec) : Prop :=
  sint.Z g.C' = r.c ∧ sint.Z g.T' = r.t ∧ g.Follower' = r.follower

/-- The Go `Kind` of a verdict's kind (`Accepted` .. `Error`, `iota`'s). -/
def kindW : Kind → w64
  | .accepted => W64 0 | .rejected => W64 1 | .violated => W64 2 | .error => W64 3

/-- A Go `Verdict` holding `v` (`Err` empty: `Run` never sets it). -/
def verdictRO (r : G.Verdict) (v : Verdict) : IProp GF :=
  iprop(⌜r.Kind' = kindW v.kind ∧ sint.Z r.K' = v.k ∧ r.Err' = []⌝ ∗ strsRO r.Names' v.names)

/-- A Go `*Checker` holding `c`, owned (`Next` writes it): its state read-only, its verdict, and
`KeepNotes` off (as `NewChecker` leaves it: `Run`'s checker keeps no notes). `GCs`, `At` and
`Notes` are bookkeeping no verdict reads. -/
def checkerOwn (p : Loc) (c : Checker) : IProp GF :=
  iprop(∃ g : G.Checker, p ↦ g ∗ stateRO g.State' c.state ∗ verdictRO g.Verdict' c.verdict ∗
    ⌜g.Done' = c.done ∧ g.KeepNotes' = false⌝)

/-- A Go `*Config` holding `o` (`ConfigByName`'s result): nil for `none`. -/
def configPtrRO (p : Loc) (o : Option Config) : IProp GF :=
  match o with
  | none => iprop(⌜p = null⌝)
  | some cfg => configRO p cfg

/-- A Go `*Undo` holding `u`, the struct owned (`Pre`'s result, whose `Keep` and `Suffix`
`LogDelete` and `SnapStore` then set). -/
def undoOwn (p : Loc) (u : Undo) : IProp GF :=
  iprop(∃ g : G.Undo, p ↦ g ∗
    ⌜sint.Z g.Term' = u.term ∧ sint.Z g.VoteTerm' = u.voteTerm ∧ g.VoteFor' = u.voteFor ∧
      sint.Z g.Keep' = u.keep ∧ confirmedRel g.Confirmed' u.confirmed ∧ sint.Z g.Base' = u.base⌝ ∗
    logRO g.Suffix' u.suffix ∗ logRO g.Snap' u.snap ∗ factsRO g.Msgs' u.msgs ∗ votesRO g.Votes' u.votes)

/-- A Go `*Resp` holding `r` (`ev.resp()`'s `&ev.Resp`). -/
def respPtrRO (p : Loc) (r : Resp) : IProp GF :=
  iprop(∃ g : G.Resp, p ↦□ g ∗ ⌜respRel g r⌝)

instance respPtrRO_persistent (p : Loc) (r : Resp) : Persistent (respPtrRO (GF := GF) p r) := by
  unfold respPtrRO; infer_instance

instance verdictRO_persistent (r : G.Verdict) (v : Verdict) : Persistent (verdictRO (GF := GF) r v) := by
  unfold verdictRO; infer_instance

instance configPtrRO_persistent (p : Loc) (o : Option Config) : Persistent (configPtrRO (GF := GF) p o) := by
  cases o <;> unfold configPtrRO <;> infer_instance

end defs

end HraftCheck
end EtcdGrove
end Perennial
