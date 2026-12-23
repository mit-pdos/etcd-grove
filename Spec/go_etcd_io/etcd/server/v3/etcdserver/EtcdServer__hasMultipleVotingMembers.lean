/-
`s.hasMultipleVotingMembers()` (`server.go:1300-1302`). Lean-first (no Rocq counterpart); #102 item 6
(2026-12-22).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplier
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Defs

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `s.hasMultipleVotingMembers()`: whether the cluster (`s.cluster`, read-only) has more than one voter
(some boolean; `RaftCluster.VotingMemberIDs`), at any side condition of the cluster's lock invariant
(`isRaftClusterG`), as `EtcdServer.IsLearner`. -/
abbrev EtcdServer.hasMultipleVotingMembers.spec : Prop :=
  ∀ (s cl : Loc) (RM : membership.RcSide GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvClusterAddr s ↦□ cl ∗ membership.isRaftClusterG cl RM }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"hasMultipleVotingMembers")) (Val #()))
  {{ (b : Bool), RET #b; True }}

/-- The static cluster's (`isRaftCluster`), which the server's views hold (`srvPeersOk`). -/
theorem EtcdServer.hasMultipleVotingMembers.spec_static
    (h : EtcdServer.hasMultipleVotingMembers.spec (GF := GF) (hG := hG)) (s cl : Loc) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvClusterAddr s ↦□ cl ∗ membership.isRaftCluster cl }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"hasMultipleVotingMembers")) (Val #()))
  {{ (b : Bool), RET #b; True }} := by
  iintro %Φ ⟨Hp, Hs, Hrc⟩ HΦ
  ihave ⟨%U, Hrc⟩ := membership.isRaftCluster_staticG cl $$ Hrc
  iapply (h s cl (membership.rcStatic U)) $$ [Hp Hs Hrc]
  · iframe
  iexact HΦ

end spec

end EtcdGrove
end Perennial
