/-
Lean-first (no Rocq counterpart).

# The quota workload of `examples/etcd/dist/client`, linked (#102 item 16)

`RunQuota.wp_proof` and its functions' at their callees' linked results. No axiom of its own.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.ended
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.newClient
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.maintenance__AlarmList
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.maintenance__AlarmDisarm
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.maintenance__Defragment
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.quotaAllowed
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.quotaAlarms
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.quotaPut
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.quotaTxn
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.quotaRead
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.quotaFree
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.quotaRefused
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunQuota
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintServiceLinked
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.maintenanceClient__Defragment
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.maintenanceClient__Alarm
public import Proof.go_etcd_io.etcd.client.v3.retryMaintenanceClient__Defragment
public import Proof.go_etcd_io.etcd.client.v3.retryMaintenanceClient__Alarm
public import Proof.go_etcd_io.etcd.client.v3.Link
public import Proof.go_etcd_io.etcd.client.v3.NoSpaceCallsLinked
public import Proof.go_etcd_io.etcd.client.v3.TxnPlain
public import Proof.go_etcd_io.etcd.client.v3.Client__Close
public import Proof.go_etcd_io.etcd.client.v3.WithPrefix
public import Proof.go_etcd_io.etcd.client.v3.getPrefix
public import Proof.errors.IsStatusErr
public import Proof.go_uber_org.zap.NewNop
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Link
public import Perennial.Proof.context.Link
public import Perennial.Proof.errors.Link
public import Perennial.Proof.strconv.Link
public import Proof.context.Link
public import Proof.context.WithTimeoutBackground
public import Proof.strconv.Itoa
public import Proof.strconv.FormatBool

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Net
open etcd_dist client

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

/-- A registered member serves Maintenance (`quotaReg.law`). -/
theorem quotaReg_law_holds : quotaReg.law (GF := GF) (hG := hG) := by
  intro π Γ ep ha
  unfold quMember
  exact exists_elim fun mid => exists_elim fun H => exists_elim fun fl =>
    (maintService_of_caller ep Γ none mid H fl ha).trans (exists_intro (Ψ := fun H => maintService Γ.kv H ep) H)

section calls
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]

theorem wp_newClientQ : newClient.remoteSpec (GF := GF) (hG := hG) :=
  newClient.wp_proofRemote zap.NewNop.wp_proof
    (etcdstart.NewClients.wp_proofRemote (clientv3.New.wp_proofMaint client.v3.wp_newClient)
      grpc.WithNoProxy.wp_proof)

theorem wp_retryAlarmQ : retryMaintenanceClient.Alarm.spec (GF := GF) (hG := hG) :=
  retryMaintenanceClient.Alarm.wp_proof client.v3.wp_withRepeatablePolicy
    (maintenanceClient.Alarm.wp_proof pbAlarmRequestT_reg pbAlarmResponseT_reg
      client.grpc.wp_StaticMethod client.grpc.ClientConn.wp_Invoke)

open Iris.ProofMode in
/-- Defragment at a member of the workload, whose hash relation is its own. -/
theorem wp_DefragmentQ (γ : KVNames) :
    defragmentCall (GF := GF) (hG := hG) (maintenanceReceiver (quMember γ)) := by
  intro mp ep ctx cd
  iintro %Φ ⟨#Pc, Hlt, #Hrec, #Hctx, #Hce⟩ HΦ
  iunfold maintenanceReceiver at Hrec
  icases Hrec with ⟨%cl, %conn, #Ho, #Hep, #Hready, #Hconn, #Hmem⟩
  iunfold quMember at Hmem
  icases Hmem with ⟨%H, #Hsvc⟩
  iapply (maintenance.Defragment.wp_proof (fun ep => maintService γ H ep) H γ (fun _ => .rfl)
    (retryMaintenanceClient.Defragment.wp_proof
      (maintenanceClient.Defragment.wp_proof pbDefragmentRequestT_reg pbDefragmentResponseT_reg
        client.grpc.wp_StaticMethod client.grpc.ClientConn.wp_Invoke))
    client.v3.wp_ContextError grpc.ClientConn.wp_Close mp ep ctx cd) $$ [Hlt] HΦ
  iunfold maintenanceReceiver
  iframe Hlt Pc Hctx Hce
  iexists cl, conn
  iframe #

theorem wp_IsQ : errors.IsStatusErr.spec (GF := GF) (hG := hG) :=
  errors.IsStatusErr.wp_proof _root_.Perennial.errors.wp_Is

theorem wp_quotaAllowed : quotaAllowed.spec (GF := GF) (hG := hG) :=
  quotaAllowed.wp_proof wp_IsQ

theorem wp_quotaPut : quotaPut.spec (GF := GF) (hG := hG) :=
  quotaPut.wp_proof context.wp_Background context.WithTimeoutBackground.wp_proof context.wp_ErrAny
    (kv.Put.wp_proofO client.v3.wp_OpPut client.v3.kv.wp_Do client.v3.wp_ContextError)

theorem wp_quotaTxn : quotaTxn.spec (GF := GF) (hG := hG) :=
  quotaTxn.wp_proof context.wp_Background context.WithTimeoutBackground.wp_proof context.wp_ErrAny
    client.v3.wp_OpPut client.v3.kv.wp_Txn client.v3.txn.wp_Then_plain
    (txn.Commit.wp_proofO client.v3.retryKVClient.wp_Txn client.v3.wp_ContextError)

theorem wp_quotaAlarms : quotaAlarms.spec (GF := GF) (hG := hG) :=
  quotaAlarms.wp_proof context.wp_Background context.WithTimeoutBackground.wp_proof context.wp_ErrAny
    (fun γ => maintenance.AlarmList.wp_proofT γ wp_retryAlarmQ client.v3.wp_ContextError)

theorem wp_quotaRead : quotaRead.spec (GF := GF) (hG := hG) :=
  quotaRead.wp_proof context.wp_Background context.WithTimeoutBackground.wp_proof context.wp_ErrAny
    (WithPrefix.wp_proof getPrefix.wp_proof) client.v3.kv.wp_GetNS wp_quotaAllowed

theorem wp_quotaFree (γ : KVNames) :
    quotaFree.spec (GF := GF) (hG := hG) (maintenanceReceiver (quMember γ)) :=
  quotaFree.wp_proof _ context.wp_Background context.WithTimeoutBackground.wp_proof context.wp_ErrAny
    (WithPrefix.wp_proof getPrefix.wp_proof) client.v3.kv.wp_DeleteNS client.v3.kv.wp_CompactNS wp_quotaAllowed (wp_DefragmentQ γ)

theorem wp_quotaRefused (γ : KVNames) :
    quotaRefused.spec (GF := GF) (hG := hG) (maintenanceReceiver (quMember γ)) :=
  quotaRefused.wp_proof _ wp_quotaPut wp_quotaTxn wp_IsQ

end calls

/-- **quota's orchestrator, linked.** -/
theorem wp_RunQuota [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] :
    RunQuota.spec (GF := GF) (hG := hG) :=
  RunQuota.wp_proof quotaReg_law_holds wp_newClientQ ended.wp_proof wp_quotaPut wp_quotaAlarms wp_quotaRead
    wp_quotaRefused wp_quotaFree wp_IsQ
    (fun γ => maintenance.AlarmDisarm.wp_proof γ wp_retryAlarmQ client.v3.wp_ContextError)
    context.wp_Background context.WithTimeoutBackground.wp_proof context.wp_ErrAny
    EtcdGrove.strconv.Itoa.wp_proof EtcdGrove.strconv.FormatBool.wp_proof client.v3.Client.wp_Close

end linked

end etcd_dist_client
end EtcdGrove
end Perennial
