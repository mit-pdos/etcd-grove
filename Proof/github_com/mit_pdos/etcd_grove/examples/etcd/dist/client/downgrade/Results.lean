/- Downgrade's client chain and server handler (#102 item 10), linked: the generic
`maintenance.Downgrade` over the retry client and the stub at the two Downgrade registrations
(the gRPC message models of the request and the reply), and the generated handler, which uses none. -/
module

public import Proof.go_etcd_io.etcd.client.v3.maintenance__Downgrade
public import Proof.go_etcd_io.etcd.client.v3.retryMaintenanceClient__Downgrade
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.maintenanceClient__Downgrade
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb._Maintenance_Downgrade_Handler
public import Proof.go_etcd_io.etcd.client.v3.Link
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.maint.Results
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.maint.StatusLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.maintenance__Downgrade
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.aaReq
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.aaErr
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.dgReq
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.dgRefused
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.dgNotEnabled
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunDowngrade
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.DowngradeInfo__GetEnabled
public import Proof.context.WithTimeoutBackgroundMd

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

/-- The generated stub at the two Downgrade registrations. -/
theorem etcdserverpb.maintenanceClient.wp_Downgrade [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    maintenanceClient.Downgrade.spec (GF := GF) (hG := hG) :=
  maintenanceClient.Downgrade.wp_proof pbDowngradeRequestT_reg pbDowngradeResponseT_reg
    client.grpc.wp_StaticMethod client.grpc.ClientConn.wp_Invoke

/-- `maintenance.Downgrade` on the client's own connection. -/
theorem v3.maintenance.wp_Downgrade [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    maintenance.Downgrade.spec (GF := GF) (hG := hG) :=
  maintenance.Downgrade.wp_proof
    (retryMaintenanceClient.Downgrade.wp_proof etcdserverpb.maintenanceClient.wp_Downgrade)
    client.v3.wp_ContextError

/-- The generated server handler of `Maintenance.Downgrade`. -/
theorem etcdserverpb.wp__Maintenance_Downgrade_Handler :
    EtcdGrove.etcdserverpb._Maintenance_Downgrade_Handler.spec (GF := GF) (hG := hG) :=
  EtcdGrove.etcdserverpb._Maintenance_Downgrade_Handler.wp_proof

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

open go_etcd_io.etcd.api.v3 EtcdPb in
/-- **The downgrade workload** against members with the two entries it calls (`downgradeMember`); the two
premises identify Status's gRPC message models (Downgrade's registrations are linked). -/
theorem wp_RunDowngrade [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (hStatusRequest : grpcReqModelOf GF etcdserverpb.StatusRequest.ty = some (pbStatusRequestT (GF := GF)))
    (hStatusResponse : grpcRepModelOf GF etcdserverpb.StatusResponse.ty = some (pbStatusResponseT (GF := GF))) :
    RunDowngrade.spec (GF := GF) (hG := hG) downgradeMember := by
  let R := maintenanceReceiver (GF := GF) downgradeMember
  have hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty :=
    Or.inr (by go_type_set)
  have ws : maintStatusCall R (fun _ a => iprop(⌜statusNoDowngrade a⌝)) :=
    wp_maintenance_Status_registered downgradeMember (fun _ a => iprop(⌜statusNoDowngrade a⌝))
      (fun ep => by unfold downgradeMember; exact sep_elim_left)
      hStatusRequest hStatusResponse grpc.ClientConn.wp_Close
  have wd : maintDowngradeCall R :=
    maintenance.Downgrade.wp_proofDist downgradeMember
      (fun ep => by unfold downgradeMember; exact sep_elim_right) v3.maintenance.wp_Downgrade
  have wr : dgReq.spec (maintClient R) :=
    dgReq.wp_proof R hAs
      (aaReq.wp_proof (aaErr.wp_proof context.WithTimeoutBackgroundMd.wp_proof context.wp_ErrAny)) wd
  exact RunDowngrade.wp_proof downgradeMember (maintClient R) (maintClient_ready downgradeMember)
    wp_newMaintenanceClientDist (pickInt.wp_proof github_com.goose_lang.primitive.wp_RandomUint64)
    wr (dgRefused.wp_proof _ wr)
    (dgNotEnabled.wp_proof R hAs context.wp_Background context.WithTimeoutBackground.wp_proof
      context.wp_ErrAny ws DowngradeInfo.GetEnabled.wp_proof)
    ended.wp_proof client.v3.Client.wp_Close strconv.Itoa.wp_proof

end workload

end etcd_dist_client
end EtcdGrove
end Perennial
