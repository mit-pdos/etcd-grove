/- The member's MoveLeader RPC at an endpoint (#101 item 10), beside `maintService`'s three
Maintenance RPCs: the member at `ep` serves `/etcdserverpb.Maintenance/MoveLeader` at
`maintSpecMd etcdMoveLeaderSpecV` (`moveLeaderService_of_addr`). -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MaintEndpoint
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MaintMoveLeader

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

def moveLeaderService (ep : GoString) : IProp GF :=
  iprop(isGrpcRpcsMd (Req := pbMoveLeaderRequest) (Rep := pbMoveLeaderResponse)
    [ep] go!"/etcdserverpb.Maintenance/MoveLeader" (maintSpecMd etcdMoveLeaderSpecV))

instance moveLeaderService_persistent (ep : GoString) :
    Persistent (moveLeaderService (GF := GF) ep) := by
  unfold moveLeaderService; infer_instance

end Perennial.EtcdGrove.etcd_dist_client
