/-
**The cluster's apply rows of `SetVersion`, `UpdateAttributes` and `SetDowngradeInfo`** (cluster-writers,
2026-12-08, coordinator-E #84 7525570448): `clusterApplyRest` of a cluster from its lock, its id and its logger,
a law `NewServer`'s proofs take (until then `bootOk`'s trusted clause `Hisc` and the Link laws
`bootClusterRows{,R}`). Proved over the writers' specs (`Proof/.../etcdserver/clusterRestLaw.lean`,
`clusterApplyRest_of`). Not a Go function. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapRO

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The cluster `c`'s remaining apply rows hold** (`clusterApplyRest c`) of its lock (`isRaftCluster`), its id,
its logger (read-only, a zap logger), `c` not nil, and membership's and schema's package initialization. -/
abbrev clusterRestLaw.spec : Prop :=
  ∀ (c : Loc) (cid : w64) (lg : Loc), c ≠ null →
  isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
    membership.isRaftCluster c ∗ membership.clusterCid c cid ∗
    membership.rcLgAddr c ↦□ lg ∗ zapLoggerOk lg ⊢ clusterApplyRest c

end spec

end EtcdGrove
end Perennial
