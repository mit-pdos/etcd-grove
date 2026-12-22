/- Downgrade's client chain and server handler (#102 item 10), linked: the generic
`maintenance.Downgrade` over the retry client and the stub, given the two Downgrade registrations
(the gRPC message models of the request and the reply), and the generated handler, which needs none. -/
module

public import Proof.go_etcd_io.etcd.client.v3.maintenance__Downgrade
public import Proof.go_etcd_io.etcd.client.v3.retryMaintenanceClient__Downgrade
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.maintenanceClient__Downgrade
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb._Maintenance_Downgrade_Handler
public import Proof.go_etcd_io.etcd.client.v3.Link

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI etcd_dist go_etcd_io.etcd.api.v3

section links
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- The generated stub, given the two registrations. -/
theorem etcdserverpb.maintenanceClient.wp_Downgrade_registered
    (hreq : grpcReqModelOf GF go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeRequest.ty =
      some (pbDowngradeRequestT (GF := GF)))
    (hrep : grpcRepModelOf GF go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeResponse.ty =
      some (pbDowngradeResponseT (GF := GF))) :
    maintenanceClient.Downgrade.spec (GF := GF) (hG := hG) :=
  maintenanceClient.Downgrade.wp_proof hreq hrep
    client.grpc.wp_StaticMethod client.grpc.ClientConn.wp_Invoke

/-- `maintenance.Downgrade` on the client's own connection, given the two registrations. -/
theorem v3.maintenance.wp_Downgrade_registered [HasExt reflectExt]
    (hreq : grpcReqModelOf GF go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeRequest.ty =
      some (pbDowngradeRequestT (GF := GF)))
    (hrep : grpcRepModelOf GF go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeResponse.ty =
      some (pbDowngradeResponseT (GF := GF))) :
    maintenance.Downgrade.spec (GF := GF) (hG := hG) :=
  maintenance.Downgrade.wp_proof
    (retryMaintenanceClient.Downgrade.wp_proof
      (etcdserverpb.maintenanceClient.wp_Downgrade_registered hreq hrep))
    client.v3.wp_ContextError

/-- The generated server handler of `Maintenance.Downgrade`. -/
theorem etcdserverpb.wp__Maintenance_Downgrade_Handler :
    EtcdGrove.etcdserverpb._Maintenance_Downgrade_Handler.spec (GF := GF) (hG := hG) :=
  EtcdGrove.etcdserverpb._Maintenance_Downgrade_Handler.wp_proof

end links

end etcd_dist_client
end EtcdGrove
end Perennial
