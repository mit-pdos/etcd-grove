-- The copy for the part `KvRaft/` of `RaftNoAx/Spec/go_etcd_io/raft/v3/raft__reset.lean` (etc/copy-part.py; rerun it, do not edit).
/-
Port of `election_proof/spec_raft__reset.v` (feb5c73d4).

Lean notes: the type of Rocq's untyped binder `pvs` is written out
(`GMap w64 Progress`, as `NState.prvals` forces it); `prvals_match`, `reset_matched`,
`log_last` are `prvalsMatch`, `resetMatched`, `logLast` (`Defs.lean`).
-/
module

public import KvRaft.Proof.go_etcd_io.raft.v3.InvRaftPhys

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- `reset term` clears the vote iff the term changes, clears `lead` and the vote
tally, and re-initializes the non-election state; `resetTo` (`Defs.lean`) is exactly
that. `r.step` is untouched, so `becomeFollower` -- which assigns it *before* calling
`reset` -- gets it back as it left it. The term does not move back (2026-10-10:
`raft.wp_store_Term`'s premise; every caller resets to the current term or a later
one). (2026-11-30, T2 stage 2) At a leader, `r.step` is not `stepLeader` (`becomeFollower` stores
`stepFollower` first): the leader's progress facts (`PrvalsOk`'s F2, `HldOk`) do not hold while the
term and `lead` move under the role. -/
abbrev raft.reset.spec : Prop :=
  ∀ (c : CfgM) {V : GSet w64} (r : Loc) (id : w64) (s : NState) (term : w64),
  uint.Z s.term ≤ uint.Z term →
  -- (2026-11-30, #66 tier 2, T2 stage 2: F2) at a leader, `r.step` is no longer `stepLeader`: only
  -- `becomeFollower` resets a leader, after storing `stepFollower` (`PrvalsOk`'s and `HldOk`'s window)
  (s.role = .leader → s.stepfn ≠ stepFuncOf .leader) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 ∗ ownRaftPhysCV c V r id s }}
    (App (Val (r @!! go.GoType.PointerType raft.ty @!! go!"reset")) (Val #term))
  {{ (pvs : GMap w64 Progress), RET #();
      ownRaftPhysCV c V r id { resetTo s term with prvals := pvs } ∗
      -- every peer's `Match` is `0`, the node's own `lastIndex()` (`resetMatched`,
      -- `Defs.lean`): the Visit closure writes a fresh `Progress{Match: 0, ...}` and then
      -- `pr.Match = lastIndex()` for `r.id`. `becomeLeader` needs it (`Step.win`'s
      -- `LeaderMatchOk`).
      ⌜prvalsMatch pvs = resetMatched id (logLast s.logst) s.prvals⌝ ∗
      -- (2026-10-16, stage R8a, D11) and the values the closure writes (`ResetPr`, `Defs.lean`):
      -- `Next = lastIndex + 1`, `Match` as above, no pending snapshot, `StateProbe` -- what
      -- `becomeLeader` needs for the leader's progress bound (`PrvalsOk`)
      ⌜∀ v p, pvs !! v = some p → ResetPr id (logLast s.logst) v p⌝ }}

end spec

end EtcdGrove
end Perennial
