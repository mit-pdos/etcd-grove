/-
**A deployment member's client port, linked** (2026-12-25; Lean-first, no Rocq counterpart): `embed.Etcd.serveClients.law` at member `i` of the crash
theorems.

* `Stage1.clientFrom`: what comes with the member's client listener.
* `Stage1.clientHealth_linked`: `embed.clientHealth.law`, with no hypothesis: the health endpoints of the client port, at a protocol that promises
  nothing of the member's state.
* `Stage1.metricsRights_of_reg`, `Stage1.regQsOk_promhttp`: a program can have the rights to promhttp's two metrics beside those of the packages of
  the deployment's server: no ID is asked for twice, and none is one of prometheus's own.
* `Stage1.memberDf`, `Stage1.servedAs_plain`, `_maint`, `_snapshot`: the three service tables of the deployments (`ServedTablesLinked.lean`) at member `i`.
* `Stage1.serveClients_linked`: at any table that the member serves and any KV floor `g`, over the Go laws of `embed.ServeClientsLaws` and one more, `law_Server`: `v3rpc.Server` with the options that
  `serveClients` passes (`ClientServerLinked.lean`). `MemberClientsKeepaliveLinked.lean` proves that one.

The health endpoints of the client port promise no floor, whatever `g` is.
Linking tier.
-/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.MemberServed
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.ClientServerLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MaintSnapshotClusterLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MemberHealth
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.HealthProto
public import Proof.go_etcd_io.etcd.server.v3.embed.ServeClientsLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Link
public import Proof.runtime.PkgInitRes
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Init

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 100000

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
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

/-- **The service of member `i`** in a deployment with no maintenance client, as its clients call it. -/
abbrev Stage1.memberSvc : GrpcSvc etcdDistGF := etcdSvcW (c.view d.cfg.auth) none (memberIdD d i)

/-- **Its service in a deployment with a maintenance client**, at the members' KV floors `kf` (the table of `maintAddrAt`). -/
abbrev Stage1.maintSvc (kf : w64 → Option GName) : GrpcSvc etcdDistGF :=
  etcdSvcMaintW c.view none (memberIdD d i) (CorruptionCheck.hashAnswerOk ⟨c.γ, [], W64 0⟩ c.γk) (kvFloorSeen (kf (memberIdD d i)))

/-- **What `NewServer` gives the member for its Maintenance service** in the generation `L` (`Stage1.liveLaws`): the right to defragment, and with `backup` the
slots of the running backups. -/
abbrev Stage1.memberDf (backup : Bool) (L : GooseLocalGS etcdDistGF) : Loc → apply.AEnv etcdDistGF → IProp etcdDistGF :=
  (if backup then X04.backupAt c else etcd_dist.server.liveDfAt) L

/-- **The table `Svc` is one that member `i` serves** in the generation `L`, with the KV floor `g`. -/
abbrev Stage1.ServedAs (g : Option GName) (backup : Bool) (Svc : GrpcSvc etcdDistGF) (L : GooseLocalGS etcdDistGF) : Prop :=
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  Serve_dist.ServedAs (GF := etcdDistGF) (hG := hG) d.cfg.auth true g c (memberIdD d i) (memberNet c.net (dirD d) c.γ c.γk)
    (some (Stage1.memberDf c backup L)) Svc

section tables
variable (Henv : EtcdEnv d) {lm : lease.Mode} (hs : Robust.MemberDiskI.StartOk c d bl d.cfg.auth lm) (L : GooseLocalGS etcdDistGF)
  (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads) (hrb : receiptBound etcdDistGF ≤ 2 ^ 48)
include Henv ht hrb

/-- A deployment with no maintenance client, auth on or off. -/
theorem Stage1.servedAs_plain (g : Option GName) (backup : Bool) : Stage1.ServedAs c d i g backup (Stage1.memberSvc c d i) L := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  haveI : ThreadBoundLe etcdDistGF (2 ^ 28) := ⟨by rw [show threadBound etcdDistGF = _ from ht]; unfold etcdThreads; omega⟩
  haveI : ReceiptBoundLe etcdDistGF (2 ^ 48) := ⟨hrb⟩
  exact Serve_dist.servedAs_plain (GF := etcdDistGF) (hG := hG) _ true g c _ _ _ Henv.leasePeers
    (by unfold srvLevels; rw [show threadBound etcdDistGF = _ from ht]; unfold etcdThreads srvLevelK srvRevokeK; omega) inferInstance

include hs in
/-- A deployment with a maintenance client (`clusterStartDCC_maint`), each member at its own floor `kf mid`. -/
theorem Stage1.servedAs_maint (ha : d.cfg.auth = false) (kf : w64 → Option GName) :
    Stage1.ServedAs c d i (kf (memberIdD d i)) false (Stage1.maintSvc c d i kf) L := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  haveI : ThreadBoundLe etcdDistGF (2 ^ 28) := ⟨by rw [show threadBound etcdDistGF = _ from ht]; unfold etcdThreads; omega⟩
  haveI : ReceiptBoundLe etcdDistGF (2 ^ 48) := ⟨hrb⟩
  unfold Stage1.ServedAs
  rw [ha]
  exact Serve_dist.servedAs_maint (GF := etcdDistGF) (hG := hG) true _ c _ _ server.srvLiveDf Henv.leasePeers
    (by unfold srvLevels; rw [show threadBound etcdDistGF = _ from ht]; unfold etcdThreads srvLevelK srvRevokeK; omega) inferInstance
    hs.1.2.2.2.2.2.1 (fun s E => maintDefrag_callee EtcdServer.wp_Defragment s E)

include hs in
/-- A deployment with one voter and a backup client (`clusterStartDCC_maint_snapshot`; the table of `snapshotAddrAt`). -/
theorem Stage1.servedAs_snapshot (ha : d.cfg.auth = false) (kf : w64 → Option GName) (h : backend.SnapshotPipe.eligible c.γ)
    (digest : List w8 → List w8) (hashState : GoInterfaceOk → List w8 → IProp etcdDistGF)
    (hNew : letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; backend.SnapshotPipe.hashFactory hashState digest)
    (hdigest : ∀ bs, (digest bs).length = 32) :
    Stage1.ServedAs c d i (kf (memberIdD d i)) true (snapshotSvc kf c (memberIdD d i) digest) L := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  haveI : ThreadBoundLe etcdDistGF (2 ^ 28) := ⟨by rw [show threadBound etcdDistGF = _ from ht]; unfold etcdThreads; omega⟩
  haveI : ReceiptBoundLe etcdDistGF (2 ^ 48) := ⟨hrb⟩
  unfold Stage1.ServedAs
  rw [ha]
  exact Serve_dist.servedAs_snapshot (GF := etcdDistGF) (hG := hG) true _ c _ _ Henv.leasePeers
    (by unfold srvLevels; rw [show threadBound etcdDistGF = _ from ht]; unfold etcdThreads srvLevelK srvRevokeK; omega) inferInstance
    hs.1.2.2.2.2.2.1 h digest hashState hNew hdigest (fun s E => maintDefrag_callee EtcdServer.wp_Defragment s E)

end tables

/-- **What comes with the member's client listener** (exclusive), at the client address `la` and the generation `L`: the address is the member's gRPC
address, at the table `Svc`, no other start of the member's clients' links has happened in this generation, the cluster's facts (from which the pinned workload), and
promhttp's two metrics are not registered. -/
def Stage1.clientFrom (g : Option GName) (Svc : GrpcSvc etcdDistGF) (la : GoString) (L : GooseLocalGS etcdDistGF) (high : List EntryModel) : IProp etcdDistGF :=
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop((∃ σ : NetSlotGS, grpcAddrAt (Gg := hG.goose_globalGS) (π := π) (σ := σ) la Svc) ∗
    startBoth d.cfg.auth g (c.view d.cfg.auth) (memberIdD d i) high ∗
    kvWlIsM d.cfg.auth (c.view d.cfg.auth).kv none ∗ embed.metricsRights (hG := hG))

/-- **promhttp's rights, from the run's registration rights** (`Stage1.regKeys_allocPromhttp`), once prometheus is initialized **at the run's registry name**.
The fact of a package that imports prometheus, `etcdmain`'s say, has prometheus's only at some name (`isPkgInitSome`). The first run of the program's
initializer returns it at the run's (`dist.server.wp_initialize'_first`; `Stage1.wrapperInit_metricsRights`, `MetricsRightsLinked.lean`). -/
theorem Stage1.metricsRights_of_reg [prometheus.PromRegGS etcdDistGF] (L : GooseLocalGS etcdDistGF) (q : GoString) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.prometheus.client_golang.prometheus ∗
      prometheus.regRes (hG := hG) (q, embed.promhttpNames, []) ⊢ embed.metricsRights (GF := etcdDistGF) (hG := hG) := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro ⟨#Hp, H⟩
  ihave #Hp' := github_com.prometheus.client_golang.prometheus.promInit_of_isPkgInit $$ Hp
  iunfold prometheus.regRes at H
  simp only [List.append_nil]
  iunfold embed.metricsRights
  iexists _
  iframe Hp' H

/-- **They can be allocated with the rights of the server's packages.** -/
theorem Stage1.regQsOk_promhttp : prometheus.regQsOk (server.regQs ++ [(go!"promhttp", embed.promhttpNames, [])]) :=
  prometheus.regQsOk_of_keys _ _ rfl (by decide +kernel) (by decide +kernel)

/-- **The run's registration rights with promhttp's**, at the program's start: the rights of the packages `qs` (for the package initializers) and, apart, promhttp's
two, which `Stage1.metricsRights_of_reg` turns into `embed.metricsRights` with prometheus's fact at the name `_γreg`. In place of `prometheus.regKeys_alloc` at `qs`;
at `server.regQs`, `h` is `Stage1.regQsOk_promhttp`. -/
theorem Stage1.regKeys_allocPromhttp (qs : List (GoString × List GoString × List w64)) (h : prometheus.regQsOk (qs ++ [(go!"promhttp", embed.promhttpNames, [])]))
    (L : GooseLocalGS etcdDistGF) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    (⊢ |==> ∃ _γreg : prometheus.PromRegGS etcdDistGF,
      prometheus.regsFree (GF := etcdDistGF) qs ∗ prometheus.regRes (hG := hG) (go!"promhttp", embed.promhttpNames, [])) := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  imod (prometheus.regKeys_alloc (GF := etcdDistGF) _ h) with ⟨%γreg, Hregs⟩
  letI : prometheus.PromRegGS etcdDistGF := ⟨γreg⟩
  ihave Hns := prometheus.idToks_regsFree (GF := etcdDistGF) _ $$ Hregs
  imodintro
  iexists ⟨γreg⟩
  iunfold prometheus.regsFree at Hns
  iunfold prometheus.regsFree
  icases BigSepL.bigSepL_append.1 $$ Hns with ⟨H1, H2⟩
  iframe H1
  iapply BigSepL.bigSepL_singleton.1 $$ H2

/-- **A server whose health endpoints can answer** (`γg`: the names of its wait group, which each request attaches to). -/
def Stage1.healthOk (L : GooseLocalGS etcdDistGF) (srv : Loc) : IProp etcdDistGF :=
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(∃ (E : apply.AEnv etcdDistGF) (ρ : ReqNames) (γr : ReadNames) (_γg : GoNames), etcdhttp.healthReadSrv (hG := hG) srv E ρ γr true)

/-- `embed.clientHealth.law` of such a server. -/
theorem Stage1.clientHealth_linked (L : GooseLocalGS etcdDistGF) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    embed.clientHealth.law (GF := etcdDistGF) (hG := hG) (Stage1.healthOk L) := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro lg mux s regs hregs
  iintro %Φ ⟨#Hpkg, #Hlg, H, Hmux⟩ HΦ
  iunfold Stage1.healthOk at H
  icases H with ⟨%E, %ρ, %γr, %γg, #Hr⟩
  ihave #Hs : etcdhttp.healthSrv (hG := hG) s E ρ γr true $$ []
  · iapply etcdhttp.healthSrv_of_read EtcdServer.wp_Alarms s E ρ γr true
    ihave #Hr' := Hr
    iunfold etcdhttp.healthReadSrv at Hr'
    icases Hr' with ⟨#Hq, #Hrd, -⟩
    iframe Hq Hrd Hr
    iPkgInit
  iapply etcdhttp.wp_HandleHealth ⟨fun _ => healthProtoOf true (fun _ => iprop(True))⟩ go!"" lg mux s E ρ γr true (W64 0) γg true (fun _ => iprop(True)) regs
    (by
      intro p hp hr
      have h := hregs p hr
      revert hp
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at h
      rcases h with rfl | rfl | rfl <;> decide)
    (healthProto_addrOk true (fun _ => iprop(True))) $$ [Hmux]
  · iframe Hpkg Hlg Hs Hmux
    iapply etcdhttp.healthFreshAt_true
  inext
  iintro -
  iapply HΦ
  itrivial

/-- **`(e *Etcd).serveClients()` at member `i`** (see the file header). -/
theorem Stage1.serveClients_linked (Henv : EtcdEnv d) {lm : lease.Mode} (hs : Robust.MemberDiskI.StartOk c d bl d.cfg.auth lm)
    (g : Option GName) (backup wt : Bool) (Svc : GrpcSvc etcdDistGF)
    (L : GooseLocalGS etcdDistGF) (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (hrb : receiptBound etcdDistGF ≤ 2 ^ 48) (la : GoString) (high : List EntryModel)
    (hS : Stage1.ServedAs c d i g backup Svc L) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    v3rpc.Server.withMaintenanceOpts (GF := etcdDistGF) (hG := hG) embed.clientOptOk (fun _ _ => iprop(True)) CorruptionCheck.maintenanceAt →
    net.http.godebugHttpmuxgo121 ≠ go!"1" → embed.ServeClientsLaws (GF := etcdDistGF) (hG := hG) Svc →
    embed.Etcd.serveClients.law (GF := etcdDistGF) (hG := hG)
      (fun l => iprop(lisServe l (netAccepted la (fun _ => grpcCliPI Svc) (fun _ => grpcSrvPI Svc)) ∗
        Stage1.clientFrom c d i g Svc la L high))
      (Robust.memberServedRow c d i lm d.cfg.auth true (some (Stage1.memberDf c backup L)) (server.needPub lm g) wt L high) (etcdmain.serving (fun _ => iprop(True))) := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro law_Server hmux laws
  haveI : ThreadBoundLe etcdDistGF (2 ^ 28) := ⟨by rw [show threadBound etcdDistGF = _ from ht]; unfold etcdThreads; omega⟩
  haveI : ThreadBoundLe etcdDistGF (2 ^ 30) := ⟨by rw [show threadBound etcdDistGF = _ from ht]; unfold etcdThreads; omega⟩
  have hlm : (c.view d.cfg.auth).kv.lm = lm := hs.1.2.2.2.2.2.2.2.2.1
  refine embed.Etcd.serveClients.wp_linked (GF := etcdDistGF) (hG := hG) la Svc
    (Serve_dist.clientRes d.cfg.auth true g c (memberIdD d i) (memberNet c.net (dirD d) c.γ c.γk) (some (Stage1.memberDf c backup L))) (Stage1.healthOk L)
    (Stage1.clientFrom c d i g Svc la L high) _ _ Henv.repliesFit ?_
    (clientServer_law_holds d.cfg.auth true g c (memberIdD d i) _ _ Svc hS inferInstance
      (by unfold srvLevels; rw [show threadBound etcdDistGF = _ from ht]; unfold etcdThreads srvLevelK srvRevokeK; omega) law_Server)
    (Stage1.clientHealth_linked L) hmux laws
  intro srv
  iintro ⟨#Hpk, HV, HX⟩
  iunfold Robust.memberServedRow at HV
  icases HV with ⟨%lg, %ρ, %E₀, %γl, %hc, #Hzl, Hup, ⟨#Hrr, #Hrb⟩, -⟩
  iunfold Stage1.clientFrom at HX
  icases HX with ⟨#Ha, Hstart, #Hpin, Hm⟩
  icases server.memberUpAt_healthRead _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ true (fun _ => rfl) $$ Hup with ⟨Hup, %E, %γw, %hE, #Hhr, -, #Hpools⟩
  ihave ⟨-, #Hvp⟩ := (srvReqPools_never srv E ρ.rd).1 $$ []
  · iExactEq Hpools; rfl
  iunfold srvVerPool at Hvp
  icases Hvp with ⟨%_, %γg, -⟩
  ihave #Hruns : etcdmain.serverRuns (hG := hG) srv $$ []
  · ihave #Hq := Hhr
    iunfold etcdhttp.healthReadSrv at Hq
    icases Hq with ⟨#Hq, -⟩
    iunfold isServerReqM at Hq
    icases Hq with ⟨⟨%v, #Hv⟩, -⟩
    iunfold srvReqFieldsAtM at Hv
    icases Hv with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, #Hdn, #Hdc, #Hmid, -⟩
    iunfold etcdmain.serverRuns
    isplitr
    · iexact Hrr
    isplitr
    · iexists v.done
      isplitr
      · iexact Hdn
      iexact Hdc
    iexists v.memberID
    iexact Hmid
  ihave ⟨Ht, Hmem⟩ := clientMember_of_memberUp d.cfg.auth true true g c srv ρ E₀ lg (memberNet c.net (dirD d) c.γ c.γk) (memberIdD d i) lm γl
    high hc hlm _ wt $$ [Hup Hstart]
  · iframe Hup Hstart Hrb Hzl Hpin
    isplitr
    · iPkgInit
    isplitr
    · iPkgInit
    iapply v3rpc.eofVar_of_init
    iPkgInit
  imodintro
  isplitr
  · iexact Ha
  iframe Ht Hm Hmem
  isplitr
  · iunfold Stage1.healthOk
    iexists E, _, _, γg
    iexact Hhr
  iunfold etcdmain.serving
  iframe Hruns

end member

end Perennial.EtcdGrove.etcd_dist.Skel
