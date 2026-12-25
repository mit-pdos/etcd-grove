/-
**A deployment member's client port, linked** (2026-12-25; Lean-first, no Rocq counterpart): `embed.Etcd.serveClients.law` at member `i` of the crash
theorems.

* `Stage1.clientFrom`: what comes with the member's client listener.
* `Stage1.clientHealth_linked`: `embed.clientHealth.law`, with no hypothesis: the health endpoints of the client port, at a protocol that promises
  nothing of the member's state.
* `Stage1.metricsRights_of_reg`, `Stage1.regQsOk_promhttp`: a program can have the rights to promhttp's two metrics beside those of the packages of
  the deployment's server: no ID is asked for twice, and none is one of prometheus's own.
* `Stage1.serveClients_linked`: over the Go laws of `embed.ServeClientsLaws` and one more, `law_Server`: `v3rpc.Server` with the options that
  `serveClients` passes (`ClientServerLinked.lean`).

Members with no KV floor (`startBoth`'s `none`): a deployment whose clients keep a floor (`examples/etcd/dist`'s maintenance clients) is not covered.
Linking tier.
-/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.MemberServed
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.ClientServerLinked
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

/-- **The service of member `i`**, as its clients call it. -/
abbrev Stage1.memberSvc : GrpcSvc etcdDistGF := etcdSvcW (c.view d.cfg.auth) none (memberIdD d i)

/-- **What comes with the member's client listener** (exclusive), at the client address `la` and the generation `L`: the address is the member's gRPC
address, no other start of the member's clients' links has happened in this generation, the cluster's facts (from which the pinned workload), and
promhttp's two metrics are not registered. -/
def Stage1.clientFrom (la : GoString) (L : GooseLocalGS etcdDistGF) (high : List EntryModel) : IProp etcdDistGF :=
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(etcdAddrAtW (Gg := hG.goose_globalGS) la (c.view d.cfg.auth) none (memberIdD d i) ∗
    startBoth d.cfg.auth none (c.view d.cfg.auth) (memberIdD d i) high ∗
    kvWlIsM d.cfg.auth (c.view d.cfg.auth).kv none ∗ embed.metricsRights (hG := hG))

/-- **promhttp's rights, from the run's registration rights** (`prometheus.regKeys_alloc`), once prometheus is initialized. -/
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

/-- **A server whose health endpoints can answer.** -/
def Stage1.healthOk (L : GooseLocalGS etcdDistGF) (srv : Loc) : IProp etcdDistGF :=
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(∃ (E : apply.AEnv etcdDistGF) (ρ : ReqNames) (γr : ReadNames), etcdhttp.healthReadSrv (hG := hG) srv E ρ γr)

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
  icases H with ⟨%E, %ρ, %γr, #Hr⟩
  ihave #Hs : etcdhttp.healthSrv (hG := hG) s E ρ γr $$ []
  · iapply etcdhttp.healthSrv_of_read EtcdServer.wp_Alarms s E ρ γr
    ihave #Hr' := Hr
    iunfold etcdhttp.healthReadSrv at Hr'
    icases Hr' with ⟨#Hq, #Hrd, -⟩
    iframe Hq Hrd Hr
    iPkgInit
  iapply etcdhttp.wp_HandleHealth ⟨fun _ => healthProtoOf ρ.kv.au (fun _ => iprop(True))⟩ go!"" lg mux s E ρ γr (W64 0) (fun _ => iprop(True)) regs
    (by
      intro p hp hr
      have h := hregs p hr
      revert hp
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at h
      rcases h with rfl | rfl | rfl <;> decide)
    (healthProto_addrOk ρ.kv.au (fun _ => iprop(True))) $$ [Hmux]
  · iframe Hpkg Hlg Hs Hmux
    iapply etcdhttp.healthFreshAt_true
  inext
  iintro -
  iapply HΦ
  itrivial

/-- **`(e *Etcd).serveClients()` at member `i`** (see the file header). -/
theorem Stage1.serveClients_linked (Henv : EtcdEnv d) {lm : lease.Mode} (hs : Robust.MemberDiskI.StartOk c d bl d.cfg.auth lm)
    (df : Option (Loc → apply.AEnv etcdDistGF → IProp etcdDistGF)) (wt : Bool)
    (L : GooseLocalGS etcdDistGF) (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (hrb : receiptBound etcdDistGF ≤ 2 ^ 48) (la : GoString) (high : List EntryModel) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    v3rpc.Server.withMaintenanceOpts (GF := etcdDistGF) (hG := hG) embed.clientOptOk (fun _ _ => iprop(True)) (fun _ _ _ => iprop(True)) →
    embed.ServeClientsLaws (GF := etcdDistGF) (hG := hG) (Stage1.memberSvc c d i) →
    embed.Etcd.serveClients.law (GF := etcdDistGF) (hG := hG)
      (fun l => iprop(lisServe l (netAccepted la (fun _ => grpcCliPI (Stage1.memberSvc c d i)) (fun _ => grpcSrvPI (Stage1.memberSvc c d i))) ∗
        Stage1.clientFrom c d i la L high))
      (Robust.memberServedRow c d i lm d.cfg.auth true df (server.needPub lm none) wt L high) (etcdmain.serving (fun _ => iprop(True))) := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro law_Server laws
  haveI : ThreadBoundLe etcdDistGF (2 ^ 28) := ⟨by rw [show threadBound etcdDistGF = _ from ht]; unfold etcdThreads; omega⟩
  haveI : ThreadBoundLe etcdDistGF (2 ^ 30) := ⟨by rw [show threadBound etcdDistGF = _ from ht]; unfold etcdThreads; omega⟩
  haveI : ReceiptBoundLe etcdDistGF (2 ^ 48) := ⟨hrb⟩
  have HLv : srvLevels (GF := etcdDistGF) := by
    unfold srvLevels; rw [show threadBound etcdDistGF = _ from ht]; unfold etcdThreads srvLevelK srvRevokeK; omega
  have hlm : (c.view d.cfg.auth).kv.lm = lm := hs.1.2.2.2.2.2.2.2.2.1
  refine embed.Etcd.serveClients.wp_linked (GF := etcdDistGF) (hG := hG) la (Stage1.memberSvc c d i)
    (Serve_dist.clientRes d.cfg.auth (c.view d.cfg.auth) (memberIdD d i) (memberNet c.net (dirD d) c.γ c.γk)) (Stage1.healthOk L)
    (Stage1.clientFrom c d i la L high) _ _ Henv.underQuota Henv.repliesFit ?_
    (clientServer_law_holds d.cfg.auth (c.view d.cfg.auth) (memberIdD d i) _ rfl Henv.leasePeers Henv.underQuota HLv inferInstance law_Server)
    (Stage1.clientHealth_linked L) laws
  intro srv
  iintro ⟨#Hpk, HV, HX⟩
  iunfold Robust.memberServedRow at HV
  icases HV with ⟨%lg, %ρ, %E₀, %γl, %hc, #Hzl, Hup, ⟨#Hrr, #Hrb⟩, -⟩
  iunfold Stage1.clientFrom at HX
  icases HX with ⟨#Ha, Hstart, #Hpin, Hm⟩
  icases server.memberUpAt_healthRead _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ $$ Hup with ⟨Hup, %E, %γw, %hE, #Hhr, -, -⟩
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
  ihave ⟨Ht, Hmem⟩ := clientMember_of_memberUp d.cfg.auth true srv ρ E₀ lg (memberNet c.net (dirD d) c.γ c.γk) (memberIdD d i) lm γl
    (c.view d.cfg.auth) high (Robust.serveCongrAt.basic hc.1) hlm df wt $$ [Hup Hstart]
  · iframe Hup Hstart Hrb Hzl Hpin
    isplitr
    · iPkgInit
    isplitr
    · iPkgInit
    iapply v3rpc.eofVar_of_init
    iPkgInit
  imodintro
  isplitr
  · iunfold etcdAddrAtW at Ha
    iexact Ha
  iframe Ht Hm Hmem
  isplitr
  · iunfold Stage1.healthOk
    iexists E, _, _
    iexact Hhr
  iunfold etcdmain.serving
  iframe Hruns

end member

end Perennial.EtcdGrove.etcd_dist.Skel
