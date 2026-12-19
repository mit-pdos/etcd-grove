/-
# `etcd/dist/client`: the lease workloads and Maintenance client (#50 F2/F7, 2026-11-26)

The three lease workloads' runs of `examples/etcd/dist/client` with every callee's proof plugged in, at the
interim lease axioms (`notes/etcd-dist-f7.md`; the lead's request of #50 03:48Z: linked boot lemmas in a
non-statement linking module, the root of `etc/tcb-collections/etcd-dist-lease.txt`, no new top-level statement;
named `Results.lean`, not `LeaseResults.lean`, because `etc/proof_roots.py` takes its roots from `Link`/`MainLinked`/
`Results`/`TopLevelRobustness` files only):
- `wp_RunLeaseRead` (a cluster at lease mode `none`): `leaseReadCheck` over `newClient`, `leaseList.spec`
  (`Client_LeaseLeases_dist`), `Client_LeaseTimeToLive_dist`;
- `wp_RunLeaseCatchup` (lease mode `revocable`): the first and confirming grants order two listings.
- `wp_RunLeaseExpiry` (lease mode `revocable`): `leaseGrant.spec` (`Lease_GrantLive_dist`), `leaseList.specLive`
  (`Lease_LeasesLive_dist`), `gone`.
The client's `newClient` is over `etcdstart`'s linked `NewClients`,
`Client.Close` its trust-boundary axiom, `context`'s and `time.Sleep`'s linked results.

The lease mode and the lessor names' facts these runs' specs take (`Γ.kv.lm`, distinct `Γ.ls`, every member's
`leaseMember`) are what the cluster's start at that mode gives (`server/ClusterStartD.lean`, `clusterStartDL`:
`c.γk.lm = lm`, `c.NamesInj`, every member's `lease.lessorSlot`); the orchestrator's dispatch to them
(`MainReady`'s `switch`) is not linked here.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunLeaseRead
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunLeaseCatchup
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.GrantBarrier
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.catchupMissing
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.catchupResult
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunLeaseExpiry
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.leaseReadCheck
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.leaseGrant
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.leaseList
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.gone
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.listed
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
public import Proof.google_golang_org.grpc.ClientConn__Close
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.maintRound
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunMaint
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.pickInt
public import Perennial.Proof.github_com.goose_lang.primitive.Link
public import Proof.strconv.Itoa
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.ended
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.newClient
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.LeaseGrantDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.LeaseGrantLiveDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.LeaseLeasesGrantedDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.LeaseLeasesLiveDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ClientLeaseLeasesDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.ClientLeaseTTLDist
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

/-- `newClient`, linked (`etcdstart`'s `NewClients`, `zap.NewNop`'s axiom). -/
theorem wp_newClientDist [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] : newClient.spec (GF := GF) (hG := hG) :=
  newClient.wp_proof zap.NewNop.wp_proof etcdstart.wp_NewClients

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
    wp_alarm ended.wp_proof Client.Close.wp_proof strconv.Itoa.wp_proof
    sync.Mutex.wp_Lock sync.Mutex.wp_Unlock

open Iris.ProofMode go_etcd_io.etcd.api.v3 in
/-- Run the translated workload against any cluster providing the three
Maintenance entries and a shared agreement law. The six premises identify
the gRPC message models for the opaque registries. -/
theorem wp_RunMaint_registered [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    [HasExt reflectExt] (H : w64 → w64 → w32 → IProp GF)
    (hDefragmentRequest : grpcReqModelOf GF etcdserverpb.DefragmentRequest.ty = some (pbDefragmentRequestT (GF := GF)))
    (hDefragmentResponse : grpcRepModelOf GF etcdserverpb.DefragmentResponse.ty = some (pbDefragmentResponseT (GF := GF)))
    (hHashKVRequest : grpcReqModelOf GF etcdserverpb.HashKVRequest.ty = some (pbHashKVRequestT (GF := GF)))
    (hHashKVResponse : grpcRepModelOf GF etcdserverpb.HashKVResponse.ty = some (pbHashKVResponseT (GF := GF)))
    (hAlarmRequest : grpcReqModelOf GF etcdserverpb.AlarmRequest.ty = some (pbAlarmRequestT (GF := GF)))
    (hAlarmResponse : grpcRepModelOf GF etcdserverpb.AlarmResponse.ty = some (pbAlarmResponseT (GF := GF)))
    : RunMaint.spec (fun ep => iprop(maintService H ep ∗ maintHashAgree H)) := by
  let Member := fun ep => iprop(maintService H ep ∗ maintHashAgree H)
  let R := maintenanceReceiver Member
  have svc : ∀ ep, Member ep ⊢ maintService H ep := fun _ => sep_elim_left
  have agree : ∀ m ep, R m ep ⊢ maintHashAgree H := by
    intro m ep
    unfold R maintenanceReceiver Member
    iintro ⟨%cl, %conn, -, -, -, -, -, #Ha⟩
    iexact Ha
  have hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty :=
    Or.inr (by go_type_set)
  have wd := maintenance.Defragment.wp_proof Member H svc
    (retryMaintenanceClient.Defragment.wp_proof
      (maintenanceClient.Defragment.wp_proof hDefragmentRequest hDefragmentResponse
        client.grpc.wp_StaticMethod client.grpc.ClientConn.wp_Invoke))
    client.v3.wp_ContextError grpc.ClientConn.Close.wp_proof
  have wh := maintenance.HashKV.wp_proof Member H svc
    (retryMaintenanceClient.HashKV.wp_proof client.v3.wp_withRepeatablePolicy
      (maintenanceClient.HashKV.wp_proof hHashKVRequest hHashKVResponse
        client.grpc.wp_StaticMethod client.grpc.ClientConn.wp_Invoke))
    client.v3.wp_ContextError grpc.ClientConn.Close.wp_proof
  have wa := maintenance.AlarmList.wp_proof Member H svc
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
    [HasExt reflectExt] (H : w64 → w64 → w32 → IProp GF) :
    RunMaint.spec (fun ep => iprop(maintService H ep ∗ maintHashAgree H)) :=
  wp_RunMaint_registered H pbDefragmentRequestT_reg pbDefragmentResponseT_reg
    pbHashKVRequestT_reg pbHashKVResponseT_reg pbAlarmRequestT_reg pbAlarmResponseT_reg

/-- **`RunLeaseRead`, linked** (lease mode `none`), at `Client_LeaseLeases_dist` and
`Client_LeaseTimeToLive_dist`. -/
theorem wp_RunLeaseRead [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] : RunLeaseRead.spec (GF := GF) (hG := hG) :=
  RunLeaseRead.wp_proof
    (leaseReadCheck.wp_proof wp_newClientDist
      (leaseList.wp_proof context.wp_Background context.WithTimeoutBackground.wp_proof context.wp_ErrAny
        (view.Client_LeaseLeases_dist.wp_proof client.v3.lessor.wp_Leases))
      context.wp_Background context.WithTimeoutBackground.wp_proof context.wp_ErrAny
      (view.Client_LeaseTimeToLive_dist.wp_proof client.v3.lessor.wp_TimeToLive) Client.Close.wp_proof)
    checked.wp_proof ended.wp_proof

/-- The revocable catch-up driver with the log-ordered grant registered by its deployment. -/
theorem wp_RunLeaseCatchup [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (hentry : grantBarrierEntry (GF := GF) (hG := hG)) :
    RunLeaseCatchup.spec (GF := GF) (hG := hG) :=
  have wpL : leaseList.specLive (GF := GF) (hG := hG) :=
    leaseList.wp_proofLive context.wp_Background context.WithTimeoutBackground.wp_proof context.wp_ErrAny
      (view.Lease_LeasesLive_dist.wp_proof client.v3.lessor.wp_Leases)
  have wpB : leaseGrant.specBarrier (GF := GF) (hG := hG) :=
    leaseGrant.wp_barrier context.wp_Background context.WithTimeoutBackground.wp_proof context.wp_ErrAny
      client.v3.lessor.wp_Grant hentry
  RunLeaseCatchup.wp_proof wpB wp_newClientDist
    (leaseGrant.wp_proof context.wp_Background context.WithTimeoutBackground.wp_proof context.wp_ErrAny
      (view.Lease_GrantLive_dist.wp_proof client.v3.lessor.wp_Grant))
    wpL listed.wp_proof (catchupMissing.wp_proof wpB wpL listed.wp_proof)
    (catchupResult.wp_proof checked.wp_proof (gone.wp_proof wpL listed.wp_proof time.wp_Sleep))
    ended.wp_proof time.wp_Sleep Client.Close.wp_proof

/-- **`RunLeaseExpiry`, linked** (lease mode `revocable`), at `Lease_GrantLive_dist` and
`Lease_LeasesLive_dist`. -/
theorem wp_RunLeaseExpiry [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] : RunLeaseExpiry.spec (GF := GF) (hG := hG) :=
  have wpL : leaseList.specLive (GF := GF) (hG := hG) :=
    leaseList.wp_proofLive context.wp_Background context.WithTimeoutBackground.wp_proof context.wp_ErrAny
      (view.Lease_LeasesLive_dist.wp_proof client.v3.lessor.wp_Leases)
  RunLeaseExpiry.wp_proof wp_newClientDist
    (leaseGrant.wp_proof context.wp_Background context.WithTimeoutBackground.wp_proof context.wp_ErrAny
      (view.Lease_GrantLive_dist.wp_proof client.v3.lessor.wp_Grant))
    wpL (gone.wp_proof wpL listed.wp_proof time.wp_Sleep)
    listed.wp_proof checked.wp_proof ended.wp_proof Client.Close.wp_proof

end links

end etcd_dist_client
end EtcdGrove
end Perennial

end
