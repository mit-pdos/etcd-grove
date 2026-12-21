/- What the moveLeader workload consumes from `Maintenance.MoveLeader` (#101 item 10): the call returns
with the level token, and nothing about the reply. Every outcome is allowed (the member is no longer the
leader, the transfer timed out, the target was removed, the reply was lost), as the service's entry
(`moveLeaderService`, at `etcdMoveLeaderSpecV`) promises nothing either. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MoveLeaderEndpoint
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MaintStatus

@[expose] public section

noncomputable section
namespace Perennial.EtcdGrove.etcd_dist_client

open Iris Iris.BI Net client etcd_dist EtcdPb go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `MoveLeader(ctx, t)` through the Maintenance object `mp` of a client of `ep`. -/
abbrev moveLeaderCall (R : Loc → GoString → IProp GF) : Prop :=
  ∀ (mp : Loc) (ep : GoString) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (t : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
      R mp ep ∗ ctxOk ci cd ∗ ctxErrClient ci cd }}
    (App (App (Val (mp @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.maintenance.ty @!!
      go!"MoveLeader")) (Val #(GoInterface.ok ci))) (Val #t))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 }}

/-- A member's two entries the workload calls: Status (with whatever `P` the deployment's server
gives of its answer; the round needs none) and MoveLeader. -/
def moveLeaderMember (P : GoString → StatusRespC → IProp GF) (ep : GoString) : IProp GF :=
  iprop(isGrpcRpcsMd (Req := pbStatusRequest) (Rep := pbStatusResponse)
      [ep] go!"/etcdserverpb.Maintenance/Status" (maintSpecMd (etcdStatusSpecV (P ep))) ∗
    moveLeaderService ep)

instance moveLeaderMember_persistent (P : GoString → StatusRespC → IProp GF) (ep : GoString) :
    Persistent (moveLeaderMember P ep) := by
  unfold moveLeaderMember; infer_instance

end Perennial.EtcdGrove.etcd_dist_client
