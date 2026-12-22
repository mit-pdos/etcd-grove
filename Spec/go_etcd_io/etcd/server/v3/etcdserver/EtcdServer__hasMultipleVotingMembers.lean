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
(some boolean; `RaftCluster.VotingMemberIDs`). -/
abbrev EtcdServer.hasMultipleVotingMembers.spec : Prop :=
  ∀ (s cl : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvClusterAddr s ↦□ cl ∗ membership.isRaftCluster cl }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"hasMultipleVotingMembers")) (Val #()))
  {{ (b : Bool), RET #b; True }}

end spec

end EtcdGrove
end Perennial
