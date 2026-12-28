/- Link the Status client path without changing the registered Maintenance
service. The two gRPC model lookups and the Close spec remain explicit premises. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.maintenance__Status
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.maintenanceClient__Status
public import Proof.go_etcd_io.etcd.client.v3.retryMaintenanceClient__Status
public import Proof.go_etcd_io.etcd.client.v3.Link
public import Spec.google_golang_org.grpc.ClientConn__Close

@[expose] public section

noncomputable section
namespace Perennial.EtcdGrove.etcd_dist_client

open Iris Iris.BI Net etcd_dist EtcdPb go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [go.Semantics] [go_etcd_io.etcd.client.v3.Assumptions]

theorem wp_maintenance_Status_registered [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (Member : GoString → IProp GF)
    [∀ ep, Persistent (Member ep)] (P : GoString → StatusRespC → IProp GF)
    (svc : ∀ ep, Member ep ⊢ isGrpcRpcsMd (Req := pbStatusRequest) (Rep := pbStatusResponse)
      [ep] go!"/etcdserverpb.Maintenance/Status" (maintSpecMd (etcdStatusSpecV (P ep))))
    (hreq : grpcReqModelOf GF etcdserverpb.StatusRequest.ty = some (pbStatusRequestT (GF := GF)))
    (hrep : grpcRepModelOf GF etcdserverpb.StatusResponse.ty = some (pbStatusResponseT (GF := GF)))
    (wp_Close : grpc.ClientConn.Close.spec (GF := GF) (hG := hG)) :
    maintStatusCall (maintenanceReceiver Member) P :=
  maintenance.Status.wp_proof Member P svc
    (retryMaintenanceClient.Status.wp_proof client.v3.wp_withRepeatablePolicy
      (maintenanceClient.Status.wp_proof hreq hrep
        client.grpc.wp_StaticMethod client.grpc.ClientConn.wp_Invoke))
    client.v3.wp_ContextError wp_Close

end Perennial.EtcdGrove.etcd_dist_client
