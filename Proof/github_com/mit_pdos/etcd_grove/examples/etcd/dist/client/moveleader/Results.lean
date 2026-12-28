/- MoveLeader's client chain and server handler (#101 item 10), linked: the generic
`maintenance.MoveLeader` over the retry client and the stub at the two MoveLeader registrations,
the generated handler, and the client side of the moveLeader workload (`RunMoveLeader`). -/
module

public import Proof.go_etcd_io.etcd.client.v3.maintenance__MoveLeader
public import Proof.go_etcd_io.etcd.client.v3.retryMaintenanceClient__MoveLeader
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.maintenanceClient__MoveLeader
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb._Maintenance_MoveLeader_Handler
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintMsgSat
public import Proof.go_etcd_io.etcd.client.v3.Link
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.maint.Results
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.maint.StatusLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.maintenance__MoveLeader
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.moveRound
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunMoveLeader
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.ResponseHeader__GetMemberIdStatus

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
theorem etcdserverpb.maintenanceClient.wp_MoveLeader [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    maintenanceClient.MoveLeader.spec (GF := GF) (hG := hG) :=
  maintenanceClient.MoveLeader.wp_proof pbMoveLeaderRequestT_reg pbMoveLeaderResponseT_reg
    client.grpc.wp_StaticMethod client.grpc.ClientConn.wp_Invoke

/-- The retry client appends the repeatable policy and calls the stub. -/
theorem v3.retryMaintenanceClient.wp_MoveLeader [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    retryMaintenanceClient.MoveLeader.spec (GF := GF) (hG := hG) :=
  retryMaintenanceClient.MoveLeader.wp_proof client.v3.wp_withRepeatablePolicy
    etcdserverpb.maintenanceClient.wp_MoveLeader

/-- `maintenance.MoveLeader` on the client's own connection. -/
theorem v3.maintenance.wp_MoveLeader [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    maintenance.MoveLeader.spec (GF := GF) (hG := hG) :=
  maintenance.MoveLeader.wp_proof v3.retryMaintenanceClient.wp_MoveLeader client.v3.wp_ContextError

/-- The generated server handler of `Maintenance.MoveLeader`. -/
theorem etcdserverpb.wp__Maintenance_MoveLeader_Handler :
    EtcdGrove.etcdserverpb._Maintenance_MoveLeader_Handler.spec (GF := GF) (hG := hG) :=
  EtcdGrove.etcdserverpb._Maintenance_MoveLeader_Handler.wp_proof

end links

section workload
open Net

variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem' : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

open Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb in
/-- The moveLeader workload against members whose Status and MoveLeader entries are registered:
the four premises identify the two methods' gRPC message models. -/
theorem wp_RunMoveLeader_registered [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [HasExt reflectExt] (P : GoString → StatusRespC → IProp GF)
    (hStatusRequest : grpcReqModelOf GF etcdserverpb.StatusRequest.ty = some (pbStatusRequestT (GF := GF)))
    (hStatusResponse : grpcRepModelOf GF etcdserverpb.StatusResponse.ty = some (pbStatusResponseT (GF := GF)))
    (hMoveLeaderRequest : grpcReqModelOf GF etcdserverpb.MoveLeaderRequest.ty = some (pbMoveLeaderRequestT (GF := GF)))
    (hMoveLeaderResponse : grpcRepModelOf GF etcdserverpb.MoveLeaderResponse.ty = some (pbMoveLeaderResponseT (GF := GF))) :
    RunMoveLeader.spec (moveLeaderMember P) := by
  let Member := moveLeaderMember (GF := GF) P
  let R := maintenanceReceiver Member
  have hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty :=
    Or.inr (by go_type_set)
  have ws : maintStatusCall R P :=
    wp_maintenance_Status_registered Member P
      (fun ep => by unfold Member moveLeaderMember; exact sep_elim_left)
      hStatusRequest hStatusResponse grpc.ClientConn.wp_Close
  have wm : moveLeaderCall R :=
    maintenance.MoveLeader.wp_proofDist Member
      (fun ep => by unfold Member moveLeaderMember; exact sep_elim_right)
      (maintenance.MoveLeader.wp_proof
        (retryMaintenanceClient.MoveLeader.wp_proof client.v3.wp_withRepeatablePolicy
          (maintenanceClient.MoveLeader.wp_proof hMoveLeaderRequest hMoveLeaderResponse
            client.grpc.wp_StaticMethod client.grpc.ClientConn.wp_Invoke))
        client.v3.wp_ContextError)
  exact RunMoveLeader.wp_proof Member (maintClient R) (maintClient_ready Member)
    wp_newMaintenanceClientDist
    (moveRound.wp_proof R P hAs (pickInt.wp_proof github_com.goose_lang.primitive.wp_RandomUint64)
      context.wp_Background context.WithTimeoutBackground.wp_proof context.wp_ErrAny ws wm
      ResponseHeader.GetMemberId.wp_proofStatus sync.Mutex.wp_Lock sync.Mutex.wp_Unlock)
    ended.wp_proof client.v3.Client.wp_Close strconv.Itoa.wp_proof sync.Mutex.wp_Lock sync.Mutex.wp_Unlock

open go_etcd_io.etcd.api.v3 EtcdPb in
/-- The moveLeader workload with MoveLeader's two registrations linked; Status's stay premises. -/
theorem wp_RunMoveLeader [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [HasExt reflectExt] (P : GoString → StatusRespC → IProp GF)
    (hStatusRequest : grpcReqModelOf GF etcdserverpb.StatusRequest.ty = some (pbStatusRequestT (GF := GF)))
    (hStatusResponse : grpcRepModelOf GF etcdserverpb.StatusResponse.ty = some (pbStatusResponseT (GF := GF))) :
    RunMoveLeader.spec (moveLeaderMember P) :=
  wp_RunMoveLeader_registered P hStatusRequest hStatusResponse
    pbMoveLeaderRequestT_reg pbMoveLeaderResponseT_reg

end workload

end etcd_dist_client
end EtcdGrove
end Perennial
