/- Lean-first (no Rocq counterpart).

**The etcd-main branch at the crash theorems' member, from the laws that are still open** (proposal, 2026-12-25; the Go is `p2-realmain`'s, not landed).

* `distMainBranch_of`: `distMainBranch.law`, which the crash theorems take, from two hypotheses, neither of them proved:
  * `distMainLaws.law`: `etcdmain.MainLaws` at every member. It **cannot be proved as the tree is**, so `distMainBranch_of` says nothing of a program yet:
    * `gomaxprocs`, `numCPU` and `compact` are about functions translated by name only. No package's
      `Assumptions` says what these run, and the law is for every `go.Semantics`. Each needs a translated body, or a trusted one;
  * `distMainBranchHealth.law`: the same branch at a member with a health address (`--listen-metrics-urls` starts a listener that `embed.StartEtcd`'s proof
    does not cover). It runs the same functions, so the same holds of it;

What it rests on besides:

* the right to listen at the client address is `grpcAddrAt_lisAddrProto` (`InvGrpcListenOk.lean`), a theorem (approved, #102 8088818225);
* `main`'s store to `grpc.EnableTracing` is proved, by rule A1 of #102 (approved, 8088818225);
* `SetFromMap` is the text of a **proposed** change of our fork (it logs `f.String()`), which the fork does not have yet;
* `etcdhttp.HandleDebug` is over a trusted `serveVars`, `etcdhttp.HandleMetrics` over the axiom `promhttp.Handler.implOk`: **both approved in shape only: they land after an
  independent review**;
* `grpc.Server.Serve.wp_proof` with one `Stop` after `Serve`, and `transport.NewTimeoutTransport.implOk` with an error that can be read: two axioms in a stronger form
  (approved, #102 8088818225);
* `http.ServerServe_noConn_implOk`, an axiom (approved, #102: step 14 of the landing order).

`Stage1.mainBranch_holds` is the proof at a member without a health address.

No top-level theorem takes any of these.

Linking tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MainBranchLawLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.EtcdMainStartLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.EtcdMainLinked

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

/-- **`etcdmain.MainLaws` at every member of the deployment's program**, in every generation of its machine: with what `Stage1.etcdMain_run` knows there, the
premises on the deployment (`Stage1.MainPremises`), the thread bound, and that the clients' service is one that the member serves (`Stage1.ServedAs`). Not
proved. Three fields cannot be proved as the tree is (see the file header). -/
abbrev distMainLaws.law : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat) (lm : lease.Mode)
    (g : Option GName) (backup : Bool) (L : GooseLocalGS etcdDistGF) (Svc : GrpcSvc etcdDistGF),
    Stage1.MainPremises c d bl i lm → L.goose_go_local_context = lctx →
    @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads → Stage1.ServedAs c d i g backup Svc L →
    etcdmain.MainLaws (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) Svc

section member
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]

/-- **The branch at a member without a health address**: `server.EtcdMain` checks the environment and the cluster, and `etcdmain.Main` runs the member
(`Stage1.etcdMain_run`). `hAddr`: the member's address fact has its client address serving `Svc`. -/
theorem Stage1.mainBranch_holds (input : Deployment) (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat) (m : Member)
    (hm : d.members[i]? = some m) (hhealth : m.health = go!"") (Addr : IProp etcdDistGF) [Persistent Addr]
    {lm : lease.Mode} (hp : Stage1.MainPremises c d bl i lm) (g : Option GName) (backup : Bool) (Svc : GrpcSvc etcdDistGF)
    (hS : ∀ L : GooseLocalGS etcdDistGF, @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads → Stage1.ServedAs c d i g backup Svc L)
    (hAddr : Addr ⊢ ∃ σ : NetSlotGS, grpcAddrAt (Gg := G) (π := π) (σ := σ) (d.members.getD i ⟨go!"", go!"", go!"", false, go!""⟩).client Svc)
    (hlaws : distMainLaws.law) :
    mainBranch.holds input (Stage1.memberI c d bl i) c d bl i lm g Addr := by
  refine ⟨Stage1.mainLend hp, ?_⟩
  intro L hL ht cv x R qc D γb γm ds high hD Hinput
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro %Φ ⟨#Hsrv, Hmet, Hown, Htok, #Hcfg, #Hdf, #Hcf, #Hhigh, #Hcap, #Hos, #Hsi, HD, Hrun, Hstart, Hsp⟩ HΦ
  ihave %hcv : ⌜cv = configOf (d.withClientPlan input) m cv.Cluster'⌝ $$ []
  · iunfold configRepr at Hcfg
    icases Hcfg with ⟨%m', %h, -⟩
    ipureintro
    have hmm : m' = m := Option.some.inj (h.1.symm.trans hm)
    rw [← hmm]; exact h.2
  ihave #Hcl : cv.Cluster' ↦*□ d.members.map peerOf $$ []
  · iunfold configRepr at Hcfg
    icases Hcfg with ⟨%m', -, #H⟩
    iExactEq H; rfl
  obtain ⟨hok, hret⟩ := configOf_argsOk Hinput (m := m) (List.mem_of_getElem? hm) cv.Cluster'
  have hH : cv.Health' = go!"" := by rw [hcv]; exact hhealth
  have hnoH : ∀ c : server.Config, c.Health' = go!"" → memberArgCfg c = c := by
    intro c h; cases c; simp only at h; subst h; rfl
  have hcvA : memberArgCfg cv = cv := hnoH cv hH
  rw [← hcv, hcvA] at hok
  -- the same configuration with `d`'s auth mode, which no flag has
  have hflags := Stage1.memberFlags_auth (d := d) cv d.cfg.auth
  have hmain : server.mainRuns (hG := hG)
      iprop(Stage1.mainBooted hp L ∗ embed.metricsRights (GF := etcdDistGF) (hG := hG) ∗ ownInitLb (mainBranch.table L x) ∅ ∗ threadTok ∗
        isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
        configRepr { cv with Auth' := d.cfg.auth } d i ∗ memberDistFacts c d bl i Addr ∗ monoListLbOwn (c.view d.cfg.auth).kv.rlog high ∗
        authExpiryCap d.cfg.auth c.γk ∗ startBoth d.cfg.auth g (c.view d.cfg.auth) (memberIdD d i) high ∗
        spenderRun ⟨c.γ, [], W64 0⟩ c.γk (memberIdD d i) (c.fr (memberIdD d i))) cv (d.members.map peerOf) := by
    intro argsSl
    iintro %Ψ ⟨Henv, #Hargs, Hboot, Hmet, Hown, Htok, #Hsrv, #Hcfg, #Hdf, #Hhigh, #Hcap, Hstart, Hsp⟩ HΨ
    iunfold server.mainEnvOk at Henv
    icases Henv with ⟨#Hpx, Hclean⟩
    iunfold server.etcdEnvClean at Hclean
    icases Hclean with %henv
    ihave #Hmain : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdmain $$ []
    · iPkgInit
    ihave %hcl : ⌜cv.Client' = (d.members.getD i ⟨go!"", go!"", go!"", false, go!""⟩).client⌝ $$ []
    · ipureintro
      rw [List.getD_eq_getElem?_getD, hm, hcv]; rfl
    ihave #Hac : ∃ σ : NetSlotGS, grpcAddrAt (Gg := G) (π := π) (σ := σ) cv.Client' Svc $$ []
    · rw [hcl]
      iapply hAddr
      iunfold memberDistFacts at Hdf
      icases Hdf with ⟨-, #HA, -⟩
      iexact HA
    have hrun := Stage1.etcdMain_run (c := c) (d := d) (bl := bl) (i := i) Addr hp L hL ht g backup Svc (hS L ht)
      { cv with Auth' := d.cfg.auth } go!"etcd" argsSl (server.withMain.getIsPkgInit (GF := etcdDistGF) (hG := hG) (promreg_gs := x)) ∅ high
      (hlaws c d bl i lm g backup L Svc hp hL ht (hS L ht))
    iapply wp_wand $$ [Hboot Hmet Hown Htok Hstart Hsp]
    · iapply hrun
      iframe Hboot
      iunfold Stage1.mainRows
      iframe Hown Htok Hstart Hmet Hcfg Hdf Hhigh Hcap Hmain Hac
      isplitr
      · iunfold Stage1.wrapperGives
        iframe Hsrv Hpx
        ipureintro; exact henv.get
      isplitr
      · rw [hflags]
        unfold Stage1.memberFlags
        rw [hcvA]
        iExactEq Hargs; rfl
      split
      · iexact Hsp
      · itrivial
    · iintro %v Hf
      iexfalso; iexact Hf
  iapply server.EtcdMain.wp_linked _ cv (d.members.map peerOf) hmain hH hok.corrupt
    (fun _ => by rw [hcv]; exact hret) $$ [Hmet Hown Htok HD Hrun Hstart Hsp] HΦ
  iframe Hsrv Hcl Hmet Hown Htok Hdf Hhigh Hcap Hstart Hsp
  isplitl [HD Hrun]
  · iunfold Stage1.mainBooted
    iframe Hcf
    iexists R, qc, D, γb, γm, ds
    iframe HD Hrun Hos Hsi
    ipureintro; exact hD
  iunfold configRepr
  iexists m
  iframe Hcl
  ipureintro
  have hauth : ∀ cl, cv = configOf (d.withClientPlan input) m cl → ({ cv with Auth' := d.cfg.auth } : server.Config) = configOf d m cl :=
    fun cl h => by rw [h]; rfl
  exact ⟨hm, hauth _ hcv⟩

end member

/-- **The branch at a member with a health address.** Not proved, and not provable as the tree is (see the file header). -/
abbrev distMainBranchHealth.law : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (input d : Deployment) (c : ClusterNames) (bl : List LogEntry) (i : Nat) (m : Member)
    (lm : lease.Mode) (g : Option GName) (Addr : IProp etcdDistGF),
    m.health ≠ go!"" → d.members[i]? = some m → Stage1.MainPremises c d bl i lm → Stage1.mainAddrOk c d i g Addr →
    mainBranch.holds input (Stage1.memberI c d bl i) c d bl i lm g Addr

/-- **`distMainBranch.law` from the laws still open** (see the file header). -/
theorem distMainBranch_of (hlaws : distMainLaws.law) (hhealth : distMainBranchHealth.law) : distMainBranch.law := by
  intro _ _ _ _ _ _ input d c bl i m lm g Addr Hd hm hcret hb Henv hlx hprefix hs Hfips Hmux hA
  have hp : Stage1.MainPremises c d bl i lm := ⟨Hd, hcret, hb, Henv, hlx, hprefix, hs, Hfips, Hmux⟩
  by_cases hh : m.health = go!""
  swap
  · exact hhealth input d c bl i m lm g Addr hh hm hp hA
  have hrb : receiptBound etcdDistGF ≤ 2 ^ 48 := by have := hb; unfold etcdSteps at this; omega
  rcases hA with ⟨rfl, rfl⟩ | ⟨ha, kf, rfl, rfl⟩ | ⟨ha, helig, kf, digest, hashState, hNew, hdigest, rfl, rfl⟩
  · exact Stage1.mainBranch_holds input c d bl i m hm hh _ hp none false (Stage1.memberSvc c d i)
      (fun L ht => Stage1.servedAs_plain c d i Henv L ht hrb none false) (Stage1.addr_plain c d i) hlaws
  · exact Stage1.mainBranch_holds input c d bl i m hm hh _ hp _ false (Stage1.maintSvc c d i kf)
      (fun L ht => Stage1.servedAs_maint c d bl i Henv hs L ht hrb ha kf) (Stage1.addr_maint c d i kf) hlaws
  · exact Stage1.mainBranch_holds input c d bl i m hm hh _ hp _ true (snapshotSvc kf c (memberIdD d i) digest)
      (fun L ht => Stage1.servedAs_snapshot c d bl i Henv hs L ht hrb ha kf helig digest (hashState L) (hNew L) hdigest)
      (Stage1.addr_snapshot c d i kf digest) hlaws

#print axioms distMainBranch_of

end Perennial.EtcdGrove.etcd_dist.Skel
end
