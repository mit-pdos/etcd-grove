/-
**A deployment member's client port, with etcd's keepalive option proved** (2026-12-25; Lean-first, no Rocq counterpart): `Stage1.serveClients_linked`
without its two hypotheses about the option. `grpc.NewServer` takes the option (`grpcSrvOpt_keepalive`), and grpc's package fact has the least ping time
(`grpc.keepaliveMinIs_of_init`). Linking tier.
-/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MemberClientsLinked
public import Proof.go_etcd_io.etcd.server.v3.embed.ServerOptsLinked

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 100000

noncomputable section

namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic

section option
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]

/-- `grpc.KeepaliveParams.lawDefaults`, with no hypothesis. -/
theorem grpc.KeepaliveParams.lawDefaults_holds [HasExt Net.netExt] [go_etcd_io.etcd.server.v3.embed.Assumptions] :
    grpc.KeepaliveParams.lawDefaults (GF := GF) (hG := hG) := by
  refine grpc.KeepaliveParams.lawDefaults_of grpc.KeepaliveParams.wp_proof ?_
  iintro #Hp
  iapply grpc.keepaliveMinIs_of_init
  iPkgInit

end option

namespace etcd_dist.Skel
open Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

section member
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [main_sem : go_etcd_io.etcd.server.v3.etcdmain.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]
variable [π : NetProtoGS] (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)

/-- **`(e *Etcd).serveClients()` at member `i`** (see the file header), over the laws of `embed.ServeClientsLaws` but `keepaliveParams`. -/
theorem Stage1.serveClients_linkedKeepalive (Henv : EtcdEnv d) {lm : lease.Mode} (hs : Robust.MemberDiskI.StartOk c d bl d.cfg.auth lm)
    (g : Option GName) (backup wt : Bool) (Svc : GrpcSvc etcdDistGF)
    (L : GooseLocalGS etcdDistGF) (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (hrb : receiptBound etcdDistGF ≤ 2 ^ 48) (la : GoString) (high : List EntryModel)
    (hS : Stage1.ServedAs c d i g backup Svc L) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    (∀ _σ : NetSlotGS, embed.grpcServeStop.law (GF := etcdDistGF) (hG := hG)) →
    embed.grpcPreface.law Svc →
    http.ServerServe_noConnSpecOf (GF := etcdDistGF) (hG := hG) _root_.Perennial.net.http.Server.Serve.impl →
    etcdhttp.HandleDebug.law (GF := etcdDistGF) (hG := hG) → etcdhttp.HandleVersion.law (GF := etcdDistGF) (hG := hG) →
    etcdhttp.HandleMetrics.law (GF := etcdDistGF) (hG := hG) →
    embed.Etcd.serveClients.law (GF := etcdDistGF) (hG := hG)
      (fun l => iprop(lisServe l (netAccepted la (fun _ => grpcCliPI Svc) (fun _ => grpcSrvPI Svc)) ∗
        Stage1.clientFrom c d i g Svc la L high))
      (Robust.memberServedRow c d i lm d.cfg.auth true (some (Stage1.memberDf c backup L)) (server.needPub lm g) wt L high) (etcdmain.serving (fun _ => iprop(True))) := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro h1 h2 h3 h4 h5 h6
  haveI : ThreadBoundLe etcdDistGF (2 ^ 30) := ⟨by rw [show threadBound etcdDistGF = _ from ht]; unfold etcdThreads; omega⟩
  exact Stage1.serveClients_linked c d bl i Henv hs g backup wt Svc L ht hrb la high hS
    (embed.wp_Server_clientOpts _ _ (CorruptionCheck.constructMaintenance_of_hash v3rpc.wp_NewMaintenanceServer_hash))
    ⟨grpc.KeepaliveParams.lawDefaults_holds, h1, h2, h3, h4, h5, h6⟩

end member
end etcd_dist.Skel
end Perennial.EtcdGrove
