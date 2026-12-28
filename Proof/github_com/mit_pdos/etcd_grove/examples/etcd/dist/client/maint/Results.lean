/- The linked Maintenance workload. Keep its registrations and per-call
connection close out of the lease workloads’ trust report. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.checked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.alarmCheck
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.defragOne
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.hashCheck
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.maintenance__AlarmList
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.maintenance__Defragment
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.maintenance__HashKV
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.maintenanceClient__Defragment
public import Proof.go_etcd_io.etcd.client.v3.retryMaintenanceClient__Defragment
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.maintenanceClient__HashKV
public import Proof.go_etcd_io.etcd.client.v3.retryMaintenanceClient__HashKV
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.maintenanceClient__Alarm
public import Proof.go_etcd_io.etcd.client.v3.retryMaintenanceClient__Alarm
public import Proof.google_golang_org.grpc.CloseLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.maintRound
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunMaint
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.pickInt
public import Perennial.Proof.github_com.goose_lang.primitive.Link
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.ended
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.newClient
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Link
public import Proof.go_etcd_io.etcd.client.v3.Client__Close
public import Proof.go_uber_org.zap.NewNop
public import Perennial.Proof.context.Link
public import Proof.context.Link
public import Proof.context.WithTimeoutBackground
public import Perennial.Proof.time.Link

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Net etcd_dist

section links
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem' : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- RunMaint constructs a client for each endpoint and retains its Maintenance object. -/
theorem wp_newMaintenanceClientDist [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [HasExt reflectExt] : newClient.maintSpec (GF := GF) (hG := hG) :=
  newClient.wp_proofMaint zap.NewNop.wp_proof
    (etcdstart.NewClients.wp_proofMaint (clientv3.New.wp_proofMaint client.v3.wp_newClient)
      grpc.WithNoProxy.wp_proof)

open github_com.mit_pdos.etcd_grove.examples.etcd.dist in
/-- The three operation proofs suffice for the whole Maintenance workload.
Each successful constructor joins its client with the service facts for that endpoint.
The postcondition permits an early return on a connection error. -/
theorem wp_RunMaint_of [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [HasExt reflectExt]
    (Member : GoString → IProp GF) [∀ ep, Persistent (Member ep)]
    (Ready : Loc → GoString → IProp GF) [∀ cl ep, Persistent (Ready cl ep)]
    (ready : ∀ cl ep, isMaintenanceClient cl ep ∗ Member ep ⊢ Ready cl ep)
    (wp_defrag : maintOpSpec Ready client.defragOne)
    (wp_hash : maintOpSpec Ready client.hashCheck)
    (wp_alarm : alarmCheck.spec Ready) :
    RunMaint.spec Member :=
  RunMaint.wp_proof Member Ready ready wp_newMaintenanceClientDist
    (maintRound.wp_proof Ready (pickInt.wp_proof github_com.goose_lang.primitive.wp_RandomUint64)
      wp_defrag wp_hash wp_alarm)
    wp_alarm ended.wp_proof client.v3.Client.wp_Close strconv.Itoa.wp_proof
    sync.Mutex.wp_Lock sync.Mutex.wp_Unlock

open Iris.ProofMode go_etcd_io.etcd.api.v3 in
/-- Run the translated workload against any cluster providing the three
Maintenance entries and a shared agreement law. The six premises identify
the gRPC message models for the opaque registries. -/
theorem wp_RunMaint_registered [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [HasExt reflectExt] (γ : KVNames) (H : w64 → w64 → w32 → IProp GF)
    (hDefragmentRequest : grpcReqModelOf GF etcdserverpb.DefragmentRequest.ty = some (pbDefragmentRequestT (GF := GF)))
    (hDefragmentResponse : grpcRepModelOf GF etcdserverpb.DefragmentResponse.ty = some (pbDefragmentResponseT (GF := GF)))
    (hHashKVRequest : grpcReqModelOf GF etcdserverpb.HashKVRequest.ty = some (pbHashKVRequestT (GF := GF)))
    (hHashKVResponse : grpcRepModelOf GF etcdserverpb.HashKVResponse.ty = some (pbHashKVResponseT (GF := GF)))
    (hAlarmRequest : grpcReqModelOf GF etcdserverpb.AlarmRequest.ty = some (pbAlarmRequestT (GF := GF)))
    (hAlarmResponse : grpcRepModelOf GF etcdserverpb.AlarmResponse.ty = some (pbAlarmResponseT (GF := GF)))
    : RunMaint.spec (fun ep => iprop(maintService γ H ep ∗ maintHashAgree H)) := by
  let Member := fun ep => iprop(maintService γ H ep ∗ maintHashAgree H)
  let R := maintenanceReceiver Member
  have svc : ∀ ep, Member ep ⊢ maintService γ H ep := fun _ => sep_elim_left
  have agree : ∀ m ep, R m ep ⊢ maintHashAgree H := by
    intro m ep
    unfold R maintenanceReceiver Member
    iintro ⟨%cl, %conn, -, -, -, -, -, #Ha⟩
    iexact Ha
  have hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty :=
    Or.inr (by go_type_set)
  have wd := maintenance.Defragment.wp_proof Member H γ svc
    (retryMaintenanceClient.Defragment.wp_proof
      (maintenanceClient.Defragment.wp_proof hDefragmentRequest hDefragmentResponse
        client.grpc.wp_StaticMethod client.grpc.ClientConn.wp_Invoke))
    client.v3.wp_ContextError grpc.ClientConn.wp_Close
  have wh := maintenance.HashKV.wp_proof Member H γ svc
    (retryMaintenanceClient.HashKV.wp_proof client.v3.wp_withRepeatablePolicy
      (maintenanceClient.HashKV.wp_proof hHashKVRequest hHashKVResponse
        client.grpc.wp_StaticMethod client.grpc.ClientConn.wp_Invoke))
    client.v3.wp_ContextError grpc.ClientConn.wp_Close
  have wa := maintenance.AlarmList.wp_proof Member H γ svc
    (retryMaintenanceClient.Alarm.wp_proof client.v3.wp_withRepeatablePolicy
      (maintenanceClient.Alarm.wp_proof hAlarmRequest hAlarmResponse
        client.grpc.wp_StaticMethod client.grpc.ClientConn.wp_Invoke))
    client.v3.wp_ContextError
  exact wp_RunMaint_of Member (maintClient R) (maintClient_ready Member)
    (defragOne.wp_proof R hAs (pickInt.wp_proof github_com.goose_lang.primitive.wp_RandomUint64)
      context.wp_Background context.WithTimeoutBackground.wp_proof context.wp_ErrAny wd
      sync.Mutex.wp_Lock sync.Mutex.wp_Unlock)
    (hashCheck.wp_proof R H agree hAs (pickInt.wp_proof github_com.goose_lang.primitive.wp_RandomUint64)
      github_com.goose_lang.primitive.wp_RandomUint64 context.wp_Background
      context.WithTimeoutBackground.wp_proof context.wp_ErrAny wh sync.Mutex.wp_Lock sync.Mutex.wp_Unlock)
    (alarmCheck.wp_proof R hAs context.wp_Background context.WithTimeoutBackground.wp_proof
      context.wp_ErrAny wa sync.Mutex.wp_Lock sync.Mutex.wp_Unlock)

/-- All three Maintenance operations linked at the same cluster hash relation.
The service and agreement law are supplied by the deployment at each endpoint. -/
theorem wp_RunMaint [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [HasExt reflectExt] (γ : KVNames) (H : w64 → w64 → w32 → IProp GF) :
    RunMaint.spec (fun ep => iprop(maintService γ H ep ∗ maintHashAgree H)) :=
  wp_RunMaint_registered γ H pbDefragmentRequestT_reg pbDefragmentResponseT_reg
    pbHashKVRequestT_reg pbHashKVResponseT_reg pbAlarmRequestT_reg pbAlarmResponseT_reg

end links

end etcd_dist_client
end EtcdGrove
end Perennial

end
