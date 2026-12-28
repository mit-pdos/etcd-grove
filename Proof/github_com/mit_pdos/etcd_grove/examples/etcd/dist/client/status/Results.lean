/- Status's client chain and server handler (#101 items 4/10), linked: the singleton client's
`maintenance.Status` over the retry client and the stub at the two Status registrations, and the
generated handler. No workload uses them yet; this module makes them counted results. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.maint.StatusLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb._Maintenance_Status_Handler
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintMsgSat
public import Proof.google_golang_org.grpc.CloseLinked

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Net etcd_dist EtcdPb go_etcd_io.etcd.api.v3

section links
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `maintenance.Status` on a member's client, at the two Status registrations, for any service
at the members' endpoints that answers Status with `etcdStatusSpecV`. -/
theorem v3.maintenance.wp_Status [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (Member : GoString → IProp GF)
    [∀ ep, Persistent (Member ep)] (P : GoString → StatusRespC → IProp GF)
    (svc : ∀ ep, Member ep ⊢ isGrpcRpcsMd (Req := pbStatusRequest) (Rep := pbStatusResponse)
      [ep] go!"/etcdserverpb.Maintenance/Status" (maintSpecMd (etcdStatusSpecV (P ep)))) :
    maintStatusCall (maintenanceReceiver Member) P :=
  wp_maintenance_Status_registered Member P svc pbStatusRequestT_reg pbStatusResponseT_reg
    grpc.ClientConn.wp_Close

/-- The generated server handler of `Maintenance.Status`. -/
theorem etcdserverpb.wp__Maintenance_Status_Handler :
    EtcdGrove.etcdserverpb._Maintenance_Status_Handler.spec (GF := GF) (hG := hG) :=
  EtcdGrove.etcdserverpb._Maintenance_Status_Handler.wp_proof

end links

end etcd_dist_client
end EtcdGrove
end Perennial
