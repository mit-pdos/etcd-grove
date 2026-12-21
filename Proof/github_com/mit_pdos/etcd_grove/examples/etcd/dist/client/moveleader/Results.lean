/- MoveLeader's client chain and server handler (#101 item 10), linked: the generic
`maintenance.MoveLeader` over the retry client and the stub at the two MoveLeader registrations,
and the generated handler. No workload uses them yet; this module makes them counted results. -/
module

public import Proof.go_etcd_io.etcd.client.v3.maintenance__MoveLeader
public import Proof.go_etcd_io.etcd.client.v3.retryMaintenanceClient__MoveLeader
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.maintenanceClient__MoveLeader
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb._Maintenance_MoveLeader_Handler
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintMsgSat
public import Proof.go_etcd_io.etcd.client.v3.Link

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI etcd_dist

section links
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- The generated stub at the two MoveLeader registrations. -/
theorem etcdserverpb.maintenanceClient.wp_MoveLeader :
    maintenanceClient.MoveLeader.spec (GF := GF) (hG := hG) :=
  maintenanceClient.MoveLeader.wp_proof pbMoveLeaderRequestT_reg pbMoveLeaderResponseT_reg
    client.grpc.wp_StaticMethod client.grpc.ClientConn.wp_Invoke

/-- The retry client appends the repeatable policy and calls the stub. -/
theorem v3.retryMaintenanceClient.wp_MoveLeader :
    retryMaintenanceClient.MoveLeader.spec (GF := GF) (hG := hG) :=
  retryMaintenanceClient.MoveLeader.wp_proof client.v3.wp_withRepeatablePolicy
    etcdserverpb.maintenanceClient.wp_MoveLeader

/-- `maintenance.MoveLeader` on the client's own connection. -/
theorem v3.maintenance.wp_MoveLeader [HasExt reflectExt] :
    maintenance.MoveLeader.spec (GF := GF) (hG := hG) :=
  maintenance.MoveLeader.wp_proof v3.retryMaintenanceClient.wp_MoveLeader client.v3.wp_ContextError

/-- The generated server handler of `Maintenance.MoveLeader`. -/
theorem etcdserverpb.wp__Maintenance_MoveLeader_Handler :
    EtcdGrove.etcdserverpb._Maintenance_MoveLeader_Handler.spec (GF := GF) (hG := hG) :=
  EtcdGrove.etcdserverpb._Maintenance_MoveLeader_Handler.wp_proof

end links

end etcd_dist_client
end EtcdGrove
end Perennial
