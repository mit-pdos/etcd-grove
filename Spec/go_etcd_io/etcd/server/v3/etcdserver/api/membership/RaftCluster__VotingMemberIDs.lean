/-
`(*membership.RaftCluster).VotingMemberIDs()` (`cluster.go:831-842`; #102 item 6, 2026-12-22: the
voters' ids the graceful stop, `EtcdServer.Stop`, picks a transferee from). Lean-first (no Rocq
counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Build

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `c.VotingMemberIDs()` (`c` a cluster, at any side condition of its lock invariant,
`isRaftClusterG`), any goroutine: a fresh slice of ids. Go returns the ids of the members that are not
learners, sorted; neither is stated, as for `Members` (no caller's proof reads which ids they are:
`TryTransferLeadershipOnShutdown` takes one, which `MoveLeader` looks up again). -/
abbrev membership.RaftCluster.VotingMemberIDs.spec : Prop :=
  ∀ (c : Loc) (RM : membership.RcSide GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      membership.isRaftClusterG c RM }}
    (App (Val (c @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!! go!"VotingMemberIDs")) (Val #()))
  {{ (sl : GoSlice), RET #sl; ∃ ids : List w64, sl ↦* ids }}

/-- The static cluster's (`isRaftCluster`, `isRaftCluster_staticG`). -/
theorem membership.RaftCluster.VotingMemberIDs.spec_static
    (h : membership.RaftCluster.VotingMemberIDs.spec (GF := GF) (hG := hG)) (c : Loc) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗ membership.isRaftCluster c }}
    (App (Val (c @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!! go!"VotingMemberIDs")) (Val #()))
  {{ (sl : GoSlice), RET #sl; ∃ ids : List w64, sl ↦* ids }} := by
  iintro %Φ ⟨Hp, Hrc⟩ HΦ
  ihave ⟨%U, Hrc⟩ := membership.isRaftCluster_staticG c $$ Hrc
  iapply (h c (membership.rcStatic U)) $$ [Hp Hrc]
  · iframe
  iexact HΦ

end spec

end EtcdGrove
end Perennial
