/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/clusterRestLaw.lean` (cluster-writers, 2026-12-08):
`clusterApplyRest_of` (`ClusterLaws.lean`) over the writers' and the savers' specs.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.clusterRestLaw
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ClusterLaws

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem clusterRestLaw.wp_proof
    (hSV : membership.RaftCluster.SetVersion.spec (GF := GF) (hG := hG))
    (hUA : membership.RaftCluster.UpdateAttributes.spec (GF := GF) (hG := hG))
    (hSD : membership.RaftCluster.SetDowngradeInfo.spec (GF := GF) (hG := hG))
    (hMSM : schema.membershipBackend.MustSaveMemberToBackend.spec (GF := GF) (hG := hG))
    (hMSCV : schema.membershipBackend.MustSaveClusterVersionToBackend.spec (GF := GF) (hG := hG))
    (hMSD : schema.membershipBackend.MustSaveDowngradeToBackend.spec (GF := GF) (hG := hG))
    (hUC : api.UpdateCapability.spec (GF := GF) (hG := hG)) :
    clusterRestLaw.spec (GF := GF) (hG := hG) :=
  fun c cid lg hnn => clusterApplyRest_of hSV hUA hSD hMSM hMSCV hMSD hUC c cid lg hnn

end proof

end EtcdGrove
end Perennial
