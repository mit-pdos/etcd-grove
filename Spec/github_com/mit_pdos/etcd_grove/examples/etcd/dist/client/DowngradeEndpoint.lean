/- The member's Downgrade RPC at an endpoint (#102 item 10), beside `moveLeaderService`: the member at `ep`
serves `/etcdserverpb.Maintenance/Downgrade` at `maintSpecMd etcdDowngradeSpecV` (`downgradeService_of_addr`), and
`/etcdserverpb.Maintenance/Status` with an answer in which no downgrade is enabled (`statusRpcs_of_addr`). -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MaintEndpoint
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MaintDowngrade
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintDowngradeMsg
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.InvStatusMsg

@[expose] public section

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client etcd_dist

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The member at `ep` serves Downgrade, at the contract the clients and the servers share. -/
def downgradeService (ep : GoString) : IProp GF :=
  iprop(isGrpcRpcsMd (Req := pbDowngradeRequest) (Rep := pbDowngradeResponse)
    [ep] go!"/etcdserverpb.Maintenance/Downgrade" (maintSpecMd etcdDowngradeSpecV))

instance downgradeService_persistent (ep : GoString) :
    Persistent (downgradeService (GF := GF) ep) := by
  unfold downgradeService; infer_instance

/-- **A member's two entries the downgrade workload calls**: Status, whose answer never says that a downgrade is
enabled (`statusNoDowngrade`), and Downgrade. -/
def downgradeMember (ep : GoString) : IProp GF :=
  iprop(isGrpcRpcsMd (Req := pbStatusRequest) (Rep := pbStatusResponse)
      [ep] go!"/etcdserverpb.Maintenance/Status"
      (maintSpecMd (etcdStatusSpecV (fun a => iprop(⌜statusNoDowngrade a⌝)))) ∗
    downgradeService ep)

instance downgradeMember_persistent (ep : GoString) :
    Persistent (downgradeMember (GF := GF) ep) := by
  unfold downgradeMember; infer_instance

end Perennial.EtcdGrove.etcd_dist_client
