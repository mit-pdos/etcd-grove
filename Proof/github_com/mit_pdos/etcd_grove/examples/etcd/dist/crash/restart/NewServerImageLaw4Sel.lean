/- Lean-first (no Rocq counterpart).

**Selected-owner restart consumer (Law (4) `newServer` at an image, walk adapter, and quarter-share `Start` boundary)**
(I-B, I-L, I-S, I-W, I-F, I-CU; W06 restart consumer, codex-1 #92 7688333440):
* `imgRestartSel.law`: selected-owner twin of `imgRestart.law` (`NewServerImageLaw4.lean`), producing
  `bootContractRCQ` at `Pr := srvPr`, `LkP := ∃ L0 γl, Lk = writerLink …`, `HkOk := srvHkRowProp`, and quarter-share
  `qo := some (1/4)`.
* `restartWalk_imgSel_of_hyps`: connects `RestartHypsPrQ` + `walCatchUpCUG` + explicit existing `walkR.callees` +
  `bootstrappedCluster.Finalize.specPr` + `srvPr_rbUpdS_memBkts` via `restartWalk_adapterQ` directly to
  `bootContractRCQ` at the member's actual restart names (`{ c.γ with reg := r }`, `memberIdD d i`, `dirD d`, `2^48 - 1`).
* `builtR.selLaw`: selected-owner twin of `builtR.linkLaw` receiving `builtRF … (stageLink γil) stagePr (some (1/4))`
  from defs-only `m1/WriterStage` (`stageLink`, `stagePr`, `installedSelection`), alongside
  `dghostVar γil DFrac.discard true`.
* `newServer_law_imageSel`: connects `imgRestartSel.law`, `NewServer.specRCoreSel` (`NewServer.wp_proofRCoreSel`),
  `NodeStartSpecRK`, and `builtR.selLaw` into `Robust.MemberDiskI.newServer.law (ImgR.IB R) c d bl i`, deriving
  `ρ.rd.kv.lg = false` automatically from `ρ.rd.kv.lm = .none` and matching `stageLink γil` / `stagePr` via
  `installedSelection` (zero new deployment premises, zero `k0 = boot.length` assumption).
* `builtR_selLaw_of_E` & `newServer_law_imageSel_of_E`: connects `builtRE KS` (`NewServerRestartBuilt.lean`)
  and a single `EtcdServer.Start.spec` at `(stageLink γil, stagePr, some (1/4))` into `builtR.selLaw` and
  `Robust.MemberDiskI.newServer.law`, pairing directly with `StartImageRow.start_of_E` and `StartLentLinked.wp_StartL_of_run`.

Defs tier: zero `proof`-tier, `WriterStageLinked`, or `etcdserver.Link` imports; default `NewServerImageLaw4` untouched. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.NewServerImageLaw4
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartWalkAdapter
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.NewServerRestartCoreSpec
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.StartImageRow
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.OpenCertRestart
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterStage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvPrFinalize

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur)

section law4Sel

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]

/-- **Selected-owner restart walk conclusion** (`imgRestart.law` at `bootContractRCQ`, `Pr := srvPr`,
`Lk := writerLink`, `HkOk := srvHkRowProp`, and quarter-share `qo := some (1/4)`). -/
abbrev imgRestartSel.law (R : ImgR etcdDistGF) (KS : RestartSeams etcdDistGF)
    (c : ClusterNames) (d : Deployment) (i : Nat)
    (tickets : ApplyNames → RestartSeams etcdDistGF := fun _ => KS) (Inst : SelInst (GF := etcdDistGF) := selInstDef) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF) (x : Robust.DiskImage) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (U : BootURLs) (E : CoPset),
    L.goose_go_local_context = lctx →
    @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads →
    letI : GooseLocalGS etcdDistGF := atCtx L;
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    (↑walStoreRN : CoPset) ⊆ E → (↑idClusterN : CoPset) ⊆ E →
    idPfxOk (idPfxOf (W16 (uint.Z (memberIdD d i)))) →
    R.cfgOk cfg →
    restartWalkCfg c.γ (memberIdD d i) cfg U →
    isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      etcdstart.clusterFacts c.γ c.γk c.issued c.cnt c.wn c.fs c.gen ∗ codeImg R L (.image x) ⊢
    |={E}=> ∃ (γw γd γf : GName) (r : GName) (ρo : ReqNames) (Rf : IProp etcdDistGF),
      ⌜kvCongr ρo.rd.kv c.γk ∧ ρo.ids.gen = c.γk.ids.gen ∧
        (∀ (γA : ApplyNames) (s : Loc) (c0 : Nat),
          SrvLent.startOkI (Inst γA L γw γd γf) (((KS L γw γd γf).withTickets (tickets γA L γw γd γf)).modeAt s c0)) ∧
        (∀ γA, RestartSeam.bind.law ((KS L γw γd γf).withTickets (tickets γA L γw γd γf)) cfg.DataDir') ∧ RestartSeam.cb.law (KS L γw γd γf) ∧
        RestartSeam.hn.law (KS L γw γd γf) ∧
        (∀ (s : Loc) (γr : ReadNames) (c0 : Nat), γr.raft.raft = { c.γ with reg := r } →
          (KS L γw γd γf).Mem s γr (memberIdD d i) c0)⌝ ∗
      etcdstart.memberRestartFacts { c.γ with reg := r } ρo (memberIdD d i) ∗
      (letI : MemStorReg etcdDistGF := ⟨r⟩; memStorRegAuth (∅ : GMap Loc MemStorNamesRec)) ∗
      bootContractRCQ (KS L γw γd γf) Rf cfg U { c.γ with reg := r } (memberIdD d i) (2 ^ 48 - 1) (dirD d) ρo true
        (fun γA => srvPr { ρo.rd with raft := ⟨{ c.γ with reg := r }, [], W64 0⟩ } c.γ.boot.length γA.ph.ls)
        (fun Lk => iprop(⌜∃ L0 γl, Lk = writerLink L0 { ρo.rd with raft := ⟨{ c.γ with reg := r }, [], W64 0⟩ } c.γ.boot.length γl⌝))
        (fun γA P Hk => srvHkRowProp P { ρo.rd with raft := ⟨{ c.γ with reg := r }, [], W64 0⟩ } c.γ.boot.length γA.m0.1 Hk)
        (some (1 : Qp).half.half) (fun γA => tickets γA L γw γd γf) ∗
      Rf ∗ (KS L γw γd γf).Pb ∗
        ∀ γA : ApplyNames, restartFactsLaw ((KS L γw γd γf).withTickets (tickets γA L γw γd γf))
          cfg { c.γ with reg := r } (memberIdD d i)

/-- **Selected-owner built-row handoff law** (`builtR.linkLaw` at `m1/WriterStage`'s `stageLink γil`, `stagePr`,
and `qo := some (1/4)`): receives the restart core's discarded writer-link installation flag
`dghostVar γil DFrac.discard true` and `builtRF … (stageLink γil) stagePr (some (1/4))`. -/
abbrev builtR.selLaw (R : ImgR etcdDistGF) (KS : RestartSeams etcdDistGF)
    (tickets : ApplyNames → RestartSeams etcdDistGF := fun _ => KS) (Inst : SelInst (GF := etcdDistGF) := selInstDef) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF) (γw γd γf γil : GName)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    srv ρ E₀ lg γn idm lm γl,
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ⌜startCfgOk cfg ∧ ∀ (γA : ApplyNames) (s : Loc) (c0 : Nat),
          SrvLent.startOkI (Inst γA L γw γd γf) (((KS L γw γd γf).withTickets (tickets γA L γw γd γf)).modeAt s c0)⌝ ∗
      dghostVar γil DFrac.discard true ∗
      builtRF (KS L γw γd γf) cfg srv ρ E₀ lg γn idm lm γl (stageLink γil) stagePr (some (1 : Qp).half.half)
        (fun γA => ((KS L γw γd γf).withTickets (tickets γA L γw γd γf)).modeAt) ⊢
    R.BuiltR L srv ρ E₀ lg γn idm lm γl

set_option maxHeartbeats 800000 in
/-- **Walk-to-contract bridge at explicit existing callee specs** (no `etcdserver.Link` import):
connects `RestartHypsPrQ` (as constructed by `X04.restart_boot_Sel` at `Pr := srvPr`, `LkP := writerLink`,
`HkOk := srvHkRowProp`, `q := 1/4`) + `walCatchUpCU.spec` + `walkR.callees` + `Finalize.specPr` directly to
`bootContractRCQ` at the member's actual restart names via `restartWalk_adapterQ` and `srvPr_rbUpdS_memBkts`. -/
theorem restartWalk_imgSel_of_hyps
    [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (R : ImgR etcdDistGF) (W : RestartWI etcdDistGF) (DM : GooseLocalGS etcdDistGF → RestartDM etcdDistGF)
    (WOc : GName → bootstrappedWAL → Robust.WalAbs → RaftState → IProp etcdDistGF)
    (CU : Robust.WalAbs → w64 → Prop)
    (CR : StorContents → StorContents → Robust.WalAbs → Robust.WalAbs → Prop)
    (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
    (Hd : d.WellFormed) (hs : Robust.MemberDiskI.StartOk c d bl)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (r : GName) (ρo : ReqNames) (γw γd γf : GName)
    (hcfg : restartWalkCfg c.γ (memberIdD d i) cfg U)
    (hpok : idPfxOk (idPfxOf (W16 (uint.Z (memberIdD d i)))))
    (PrR : GooseLocalGS etcdDistGF → GName → WalH etcdDistGF → StorContents → RaftState → IProp etcdDistGF)
    (Qo : GooseLocalGS etcdDistGF → GName → RNNames etcdDistGF → IProp etcdDistGF)
    (Qs : GooseLocalGS etcdDistGF → GName → GName → GName → Fs.Ino → WalH etcdDistGF → IProp etcdDistGF)
    (Sd : GooseLocalGS etcdDistGF → GName → w64 → IProp etcdDistGF)
    (Hn : GooseLocalGS etcdDistGF → GName → IProp etcdDistGF)
    (L : GooseLocalGS etcdDistGF) (hL : L.goose_go_local_context = lctx)
    (ht : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads)
    (F : IProp etcdDistGF) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let γ := { c.γ with reg := r }
    letI : MemStorReg etcdDistGF := ⟨r⟩
    ∀ (hC : walkR.callees (GF := etcdDistGF) (hG := hG))
      (hFinPr : bootstrappedCluster.Finalize.specPr (GF := etcdDistGF) (hG := hG))
      (QdAt : ApplyNames → GName → GName → backend.BNames → Fs.Ino → backend.Data → IProp etcdDistGF)
      (H : RestartHypsPrQ R W (DM L) WOc CU cfg γ (memberIdD d i) true (1 : Qp).half.half
        (fun ρ γA => srvPr { ρ.rd with raft := ⟨γ, [], W64 0⟩ } c.γ.boot.length γA.ph.ls)
        (fun ρ Lk => iprop(⌜∃ L0 γl, Lk = writerLink L0 { ρ.rd with raft := ⟨γ, [], W64 0⟩ } c.γ.boot.length γl⌝))
        (fun ρ γA P Hk => srvHkRowProp P { ρ.rd with raft := ⟨γ, [], W64 0⟩ } c.γ.boot.length γA.m0.1 Hk) QdAt)
      (hCU : ∀ (BR MR : GName → GoInterface → backend.Data → IProp etcdDistGF),
        Robust.mrReadTx.law BR MR → Robust.bcsBuild.law BR → walCatchUpCU.spec R W WOc BR CR MR CU cfg γ),
    let K := KSwalk R W DM PrR Qo Qs Sd Hn cfg γ (memberIdD d i) L γw γd γf
    let γro : ReadNames := { ρo.rd with raft := ⟨γ, [], W64 0⟩ }
    isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      etcdstart.memberRestartFacts γ ρo (memberIdD d i) ∗ memberReceipt R (atCtx L) γw γd ⊢
      bootContractRCQ K F cfg U γ (memberIdD d i) (2 ^ 48 - 1) (dirD d) ρo true
        (fun γA => srvPr γro c.γ.boot.length γA.ph.ls)
        (fun Lk => iprop(⌜∃ L0 γl, Lk = writerLink L0 γro c.γ.boot.length γl⌝))
        (fun γA P Hk => srvHkRowProp P γro c.γ.boot.length γA.m0.1 Hk)
        (some (1 : Qp).half.half)
        (fun γA => KSwalk R W (fun L => { (DM L) with Qd := QdAt γA }) PrR Qo Qs Sd Hn
          cfg γ (memberIdD d i) L γw γd γf) := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  letI : MemStorReg etcdDistGF := ⟨r⟩
  intro γ hC hFinPr QdAt H hCU
  have hidd : memberIdD d i ∈ d.ids := by
    unfold memberIdD
    cases h : d.ids[i]? with
    | none =>
      have hn : memberIdD d i = W64 0 := by simp [memberIdD, List.getD, h]
      rw [hn] at hpok
      exact False.elim (hpok.1 rfl)
    | some x =>
      simpa only [List.getD, h, Option.getD] using List.mem_of_getElem? h
  have hp := BootGoD.distPs_perm Hd
  have Hpid : memberIdD d i ∈ distPs d := hp.mem_iff.2 hidd
  have hU := BootGoD.distURLs_initOf d
  have Hp0 : W64 0 ∉ distPs d := fun h0 =>
    (BootGoD.initMapOk Hd hU).2.1 ((BootGoD.entryIds_perm Hd hU).mem_iff.2 (hp.mem_iff.1 h0))
  have Hpdir : ∀ f ∈ distPs d, ((memBoot (LogEntry.toEntries bl 0)).lookup f).map apply.MemberM.peerURLs =
      some (dirD d f) := by
    intro f hf
    have hbl : BootLog (bootGo.ps (distURLs d) d.token) (bootGo.ctxs (distURLs d) d.token) bl := by
      rw [BootGoD.ps_eq Hd hU, BootGoD.ctxs_eq Hd hU]; exact hs.2.2.boot
    rw [memBoot_bootLog _ _ bl (BootGoD.urlsPlain Hd hU) (BootGoD.namesPlain Hd hU) hbl, ← BootGoD.dir_eq Hd hU]
    rw [← BootGoD.ps_eq Hd hU] at hf
    unfold bootGo.ps at hf
    obtain ⟨mm, hmm, rfl⟩ := List.mem_map.1 hf
    have hnd : (bootGo.ps (distURLs d) d.token).Nodup := BootGoD.members_ids_nodup Hd hU
    rw [show (bootGo.memMap (distURLs d) d.token).lookup mm.id = some mm from
      bootGo.memMap_lookup _ _ hnd mm hmm]
    unfold bootGo.dir
    rw [BootGoD.find?_id _ (BootGoD.members_ids_nodup Hd hU) mm hmm mm.id rfl]
    rfl
  have Hvs : γ.vs = distPs d := hs.1.2.2.2.2.2.2.2.1
  have Hdir : ∀ f ∈ distPs d, ((memBoot γ.boot).lookup f).map apply.MemberM.peerURLs = some (dirD d f) := by
    change ∀ f ∈ distPs d, ((memBoot c.γ.boot).lookup f).map apply.MemberM.peerURLs = some (dirD d f)
    rw [hs.2.1.1]
    exact Hpdir
  obtain ⟨Hvsb, Hid, HidOk, Hcok, Hfnc, Hns, Hwd, Hlen⟩ := hcfg
  have Hbnd : threadBound etcdDistGF ≤ backend.rdPoolN := by
    change @ThreadGS.threadBound etcdDistGF (atCtx L).goose_threadGS ≤ 2 ^ 28
    have : (atCtx L).goose_threadGS = L.goose_threadGS := rfl
    rw [this, ht]
    exact Nat.le_refl _
  have HN : 2 ^ 48 - 1 + 7 + bootWB ≤ backend.wbInit := by
    change 2 ^ 48 - 1 + 7 + bootWB ≤ backend.wbInit; decide
  exact restartWalk_adapterQ R W DM WOc CU CR cfg U γ (memberIdD d i) ρo (2 ^ 48 - 1) (dirD d) (distPs d)
    γw γd γf Hvs Hvsb Hp0 Hpid Hid HidOk Hdir Hcok Hfnc Hns Hwd Hlen HN
    PrR Qo Qs Sd Hn L hL F Hbnd hC hFinPr true (1 : Qp).half.half
    (fun ρ γA => srvPr { ρ.rd with raft := ⟨γ, [], W64 0⟩ } c.γ.boot.length γA.ph.ls)
    (fun ρ Lk => iprop(⌜∃ L0 γl, Lk = writerLink L0 { ρ.rd with raft := ⟨γ, [], W64 0⟩ } c.γ.boot.length γl⌝))
    (fun ρ γA P Hk => srvHkRowProp P { ρ.rd with raft := ⟨γ, [], W64 0⟩ } c.γ.boot.length γA.m0.1 Hk)
    QdAt (fun ρ γA rB => srvPr_rbUpdS_memBkts { ρ.rd with raft := ⟨γ, [], W64 0⟩ } c.γ.boot.length γA.ph.ls rB)
    H hCU

attribute [local instance] GooseGlobalGS.gooseInvGS

set_option maxHeartbeats 3200000 in
/-- **Law (4) at an image, selected-owner path** (`NewServerImageLaw4.newServer_law_image` at
`imgRestartSel.law`, `NewServer.specRCoreSel`, and `builtR.selLaw`): derives `ρ.rd.kv.lg = false` automatically
from `ρ.rd.kv.lm = .none` and forwards `(writerLink, srvPr, some (1/4))` plus `dghostVar γil DFrac.discard true`
directly into `hBuiltSel`. -/
theorem newServer_law_imageSel (R : ImgR etcdDistGF) (KS : RestartSeams etcdDistGF)
    (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
    (Hd : d.WellFormed) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (Henv : EtcdEnv d)
    (hSO : Robust.MemberDiskI.StartOk c d bl)
    (hnn : mvcc.api.names_nonempty.law)
    (hCoreSel : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      NewServer.specRCoreSel (GF := etcdDistGF))
    (hNS : ∀ (L : GooseLocalGS etcdDistGF) (γw γd γf r : GName),
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      NodeStartSpecRK (GF := etcdDistGF) { c.γ with reg := r } (memberIdD d i)
        (KS L γw γd γf).Sd (KS L γw γd γf).Pr (KS L γw γd γf).Qo)
    (tickets : ApplyNames → RestartSeams etcdDistGF) (Inst : SelInst (GF := etcdDistGF))
    (hImgSel : imgRestartSel.law R KS c d i tickets Inst)
    (hBuiltSel : builtR.selLaw R KS tickets Inst)
    (hClId : clId.law R c.γ.cl (memberIdD d i))
    (hCfg : cfgOk.law R d i)
    -- (#99 walx, 2026-12-19) `wal.Exist(cfg.WALDir())` before `NewServer` (`server.go` `MainLogger`) at the image:
    -- code's WAL handle read and given back (`walR.Exist.spec`, as `bootstrap.go:77`'s; `X04.restart_wal_exist` at the
    -- member)
    (hEx : ∀ (L : GooseLocalGS etcdDistGF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig), R.cfgOk cfg →
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; walR.Exist.spec R cfg)
    -- (#99 walx, 2026-12-19) the corruption checks: the adapter laws and `InitialCheck.spec`, every member's peer URLs
    -- serving the history's hash answers at any URL map tied to the directory, and the hash storage step (open)
    (hCC : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptChecks.law (GF := etcdDistGF))
    (hPeers : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      ∀ U : w64 → Option (List GoString), (∀ k us, U k = some us → us = dirD d k) →
        ⊢ hkvPeersOk U (CorruptionCheck.hkvMemberAns (GF := etcdDistGF) ⟨c.γ, [], W64 0⟩ c.γk))
    (hStore : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      ∀ (E : apply.AEnv etcdDistGF) (γr : ReadNames), v3rpc.memberOf ⟨c.γ, [], W64 0⟩ c.γk γr →
        ⊢ ∀ h : GoInterface, mvcc.api.hashStoreOk (GF := etcdDistGF) E.γ h -∗
          CorruptionCheck.storageHashOk ⟨c.γ, [], W64 0⟩ c.γk γr (mvcc.api.mvccReaders E.γ 1) h)
    (hFresh : newServerFresh.law (ImgR.IB R) c d bl i) :
    Robust.MemberDiskI.newServer.law (ImgR.IB R) c d bl i := by
  intro L γm ds cv lg hL h3
  cases ds with
  | fresh => exact hFresh L γm cv lg hL h3
  | image x =>
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  simp only at hL
  subst lc
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx ⟨fl, lctx, nh, gs, th, cr⟩⟩
  intro HEnvOff
  obtain ⟨Hcok, Hγb, Hbf⟩ := hSO
  iintro #Hpkg #Hzlg #Hcfg #Hdf #Hcf
  simp only [memberClOk, memberClD, memberClOf] at Hcok
  obtain ⟨hiss, hwn, hfs, hgen, hc0, hch, hlog, hvs, hklg, hpo, hns, hcau, hlt⟩ := Hcok
  simp only [ImgR.IB, ImgR.I, codeI, ↓reduceIte, show lease.Mode.none ≠ .revocable by decide]
  iintro Hcode
  iunfold memberDistFacts at Hdf
  icases Hdf with ⟨#Hpaf, #Hat, #Hnbg⟩
  simp only [memberClD, memberClOf]
  iunfold configRepr at Hcfg
  icases Hcfg with ⟨%m, %Hm', -⟩
  obtain ⟨hm, Hcv⟩ := Hm'
  haveI : ReceiptBoundLe etcdDistGF (2 ^ 48) := ⟨by unfold etcdSteps at hb; omega⟩
  haveI : ThreadBoundLe etcdDistGF (2 ^ 28) := ⟨by rw [h3]; unfold etcdThreads; omega⟩
  have Hrb48 : receiptBound etcdDistGF ≤ 2 ^ 48 := ReceiptBoundLe.receiptBound_le
  have Htb : threadBound etcdDistGF ≤ 2 ^ 28 := by rw [h3]; unfold etcdThreads; omega
  obtain ⟨Hidnd, -⟩ := Hd.idsNodup
  have hidm' : memberIdD d i = memberId (go!"http://" ++ m.peer) d.token := ids_getD d i m hm
  have Hdirm : go!"http://" ++ m.peer ∈ dirD d (memberIdD d i) := by
    rw [hidm', dirD_self d Hidnd i m hm]; simp
  generalize hcl' : cv.Cluster' = cl at Hcv
  subst Hcv
  iunfold server.MainLogger.nsStepB
  iintro %cfg %cluster %M %pu %cu %fgp %bch %Φe Hpre HΦe
  icases Hpre with ⟨%Hsc, #Hclm, #Hsls, #Hpu, #Hcu, #Hfg, #Hfgc, #Hflc, #Hnp, Htok⟩
  obtain ⟨Hcfgeq, Hfgp, Hdom, Hct⟩ := Hsc
  have hCfgOk := hCfg m cl lg cluster pu cu
    (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp) hm
  rw [← Hcfgeq] at hCfgOk
  rw [memberCfg_off (configOf d m cl) lg cluster pu cu _ Hcls.1] at Hcfgeq
  have hwd : cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' := by
    rw [Hcfgeq]; unfold memberCfg; exact srvWalDirOf_lit _
  subst Hcfgeq
  -- (#99 walx, 2026-12-19) `restart := wal.Exist(cfg.WALDir())` (`hEx`): code's WAL handle read and given back, `true`;
  -- then the old `NewServer` proof
  simp only [codeImg]
  icases Hcode with ⟨%γw0, %γd0, %γf0, HW0, HD0, HR0, Hrc0⟩
  wp_apply (hEx ⟨fl, lctx, nh, gs, th, cr⟩ _ hCfgOk γw0 γf0) $$ [HW0] as %rb ⟨%hrb, HW0⟩
  · iExactEq HW0; rfl
  subst hrb
  iapply HΦe
  iintro %Φ' HΦ'
  ihave Hcode : codeImg R ⟨fl, lctx, nh, gs, th, cr⟩ (.image x) $$ [HW0 HD0 HR0 Hrc0]
  · simp only [codeImg]
    iexists γw0, γd0, γf0
    iframe HD0 HR0 Hrc0
    iExactEq HW0; rfl
  have Hurls : urlsN (gmsD d) (gmOf m) ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ :=
    ⟨rfl, rfl, fun n => by rw [Hdom n, peerOf_names, ← gms_names], rfl⟩
  obtain ⟨Hidr, HU⟩ := (BootGoD.of_wf Hd).go (gmOf m) (memberIdD d i)
    (by rw [hidm']; exact gms_zip_mem d i m hm)
  obtain ⟨-, hps, -, -, hid, -⟩ := HU _ Hurls
  have hwcfg : restartWalkCfg c.γ (memberIdD d i)
      (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
      ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ := by
    refine ⟨?_, hid.symm, ?_, bootCfgOk_of _ rfl rfl rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl, rfl, rfl, hwd, ?_⟩
    · exact hvs.trans hps.symm
    · have hId : memberIdD d i = bootGo.id
          (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu
            (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
          ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ := hid.symm
      unfold bootGo.idRaftOk
      rw [← hId]
      exact Hidr
    · have hn : m.name.length ≤ 200 := Hd.members.2.2.2.2 m (List.mem_of_getElem? hm)
      change (go!"/tmp/etcd-grove-data/" ++ m.name ++ go!".etcd").length < 2 ^ 60
      simp only [List.length_append]
      have h1 : (go!"/tmp/etcd-grove-data/").length = 21 := by decide
      have h2 : (go!".etcd").length = 5 := by decide
      omega
  ihave #HpkgR : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  have hpok : idPfxOk (idPfxOf (W16 (uint.Z (memberIdD d i)))) := by
    have hidmem : d.ids.getD i (W64 0) ∈ d.ids := by
      rw [ids_getD d i m hm]
      exact List.mem_of_getElem? (ids_getElem? d i m hm)
    obtain ⟨-, hok, -⟩ := idPfxsOf_ok d.ids Hd.idsLow.1 Hd.idsLow.2
    exact hok _ (by unfold idPfxsOf; exact List.mem_map_of_mem hidmem)
  imod (hImgSel ⟨fl, lctx, nh, gs, th, cr⟩ x _ _ ⊤ rfl h3
      CoPset.subseteq_top CoPset.subseteq_top hpok hCfgOk hwcfg)
    $$ [$HpkgR $Hcf $Hcode] with ⟨%γw, %γd, %γf, %r, %ρo, %Rf, %Hρo, #Hrf, Hrauth, #Hboot, HRf, HPb, Hfacts⟩
  obtain ⟨hcgo, hgeno, hok, hbind, hcbl, hhnl, hmem⟩ := Hρo
  imod (Robust.lessorSlot_allocR (hG := hG)) with ⟨%γl, -, Hlh, Hls⟩
  imod (auth.namesFresh_alloc (GF := etcdDistGF)) with ⟨%γa, Hγa⟩
  imod (etcdstart.memberRestartFacts_alloc hnn { c.γ with reg := r } ρo (memberIdD d i)) $$ Hrf
    with ⟨%ρ, %E₀, %Φs, %Hρr, Hrb⟩
  obtain ⟨Hrn, -⟩ := Hρr
  iunfold etcdstart.memberRestartBoot at Hrb
  icases Hrb with ⟨%Hρ, %Hnsn, #Hsrl, #Hidc, #Hpfxi, #Hidk, #HNZ0, #Hpmint, #Hrdctx, Hsh, Hwt, Hkvs, Hcok',
    Hrev, Hrdn, Hlw, #Hkvρ⟩
  obtain ⟨hraft, hc0', hch', hlog', hpfx, hΦs, hNx, hrun, hau', -⟩ := Hρ
  have hcg : kvCongr ρ.rd.kv c.γk := kvCongr_trans (kvCongr_symmR Hrn.2.1) hcgo
  have hlmρ : ρ.rd.kv.lm = .none := hcg.2.2.2.2.2.2.2.2.1.trans hklg
  have hlgρ : ρ.rd.kv.lg = false := by simp [KVNames.lg, hlmρ]
  have Hbgo := BootGoD.of_wf Hd
  obtain ⟨-, -, Hnok, Hmlen, Hnlen⟩ := Hd.members
  simp only [typed.maxMembers] at Hmlen
  have Hdok : netDirOk (dirD d) := dirD_ok Hd
  have Hmm : m ∈ d.members := List.mem_of_getElem? hm
  have Hpf : addrFits m.peer := by
    refine etcd_dist.addrOk_addrFits (Hd.addrs.2 m.peer ?_)
    unfold Deployment.addrs
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨m, Hmm, by simp⟩)
  have Hcfit : addrFits m.client := by
    refine etcd_dist.addrOk_addrFits (Hd.addrs.2 m.client ?_)
    unfold Deployment.addrs
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨m, Hmm, by simp⟩)
  have Hbc : rafthttp.bootCfg (dirD d) (distPs d) := rafthttp.bootCfg_of_le _ (distPs d)
    (fun f => by rw [dirD_ne_nil Hd, Hbgo.perm.mem_iff])
    (by rw [Hbgo.perm.length_eq, ids_length]; unfold peersMax; exact Nat.le_trans Hmlen (by decide))
  have hblen : bl.length = d.ids.length := by rw [Hbf.boot.1, Hbgo.perm.length_eq]
  have Hbl : (LogEntry.toEntries bl 0).length ≤ 2 ^ 60 := by
    simp [LogEntry.toEntries, hblen, ids_length]; omega
  have Hret : d.cfg.retention = W64 0 := by
    have h := Hcls.2.2
    word
  have HrbN : receiptBound etcdDistGF ≤ (2 ^ 48 - 1) + 1 := by have := Hrb48; omega
  have HwbN : (2 ^ 48 - 1) + 7 + bootWB ≤ backend.wbInit := by unfold bootWB backend.wbInit; omega
  have hvsγ : ({ c.γ with reg := r } : SrvRaft).vs = distPs d := hvs
  have hslg : lease.runCfg (GF := etcdDistGF) ρ.rd.kv.lm .none := by rw [hlmρ]; exact lease.runCfg_none
  ihave #Hsls' : [∗map] n ↦ sl ∈ M, sl ↦*□ iuOf (gmsD d) n $$ []
  · rw [← iuP_peerOf]; iexact Hsls
  ihave #Hcci : context.isClosedchanInit (GF := etcdDistGF) $$ []
  · iapply context.isClosedchanInit_of_init
    iPkgInit
  ihave #Hnet : netHttpOk (memberNet (hG := hG) c.net (dirD d) c.γ) (memberIdD d i) $$ []
  · iapply netHttpOk_of_facts c.net c.γ d (memberIdD d i) (dirD_ok Hd).1
    isplitr
    · iexact Hpaf
    iexact Hnp
  ihave #Hpao : peerAddrsOk (memberNet (hG := hG) c.net (dirD d) c.γ) $$ []
  · iapply peerAddrsOk_of_facts c.net c.γ d
    isplitr
    · iexact Hpaf
    iexact Hnp
  ihave Hγa' : srvAuthNamesFresh γa $$ [Hγa]
  · iapply (MemberDir.namesFresh_true_iff_srv γa).1; iexact Hγa
  ihave #Hro : bootCfgRO (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
      ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ $$ []
  · iunfold bootCfgRO
    isplitr
    · iExactEq Hpu; rfl
    isplitr
    · iExactEq Hcu; rfl
    isplitr
    · iExactEq Hclm; rfl
    isplitr
    · iExactEq Hsls'; rfl
    ipureintro; exact fun _ => etcd_dist.advOk_iuOf Hd m (List.mem_of_getElem? hm)
  letI : MemStorReg etcdDistGF := ⟨r⟩
  iapply (hCoreSel ⟨fl, lctx, nh, gs, th, cr⟩
      (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
      ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ { c.γ with reg := r } (memberIdD d i)
      ρ ρo E₀ (2 ^ 48 - 1) Φs (memberNet (hG := hG) c.net (dirD d) c.γ) (dirD d) .none γl γa Rf
      (KS ⟨fl, lctx, nh, gs, th, cr⟩ γw γd γf)
      (fun γA => tickets γA ⟨fl, lctx, nh, gs, th, cr⟩ γw γd γf)
      hraft Hrn (by show c.γ.rule = _; exact Hγb.2) Hnsn hc0' hch' hau' hlgρ
      (by rw [hlmρ]; exact fun h => nomatch h) hlog'
      (show mvcc.batchLimitOk (W64 0) from ⟨by simp, by simp [mvcc.rangeLimitMax]⟩)
      (show v3rpc.etcdMaxRequestBytesOk (uint.nat (W64 1572864)) by
          simp [v3rpc.etcdMaxRequestBytesOk, v3rpc.etcdMaxRecvMsgSize, v3rpc.grpcOverheadBytes])
      v3rpc.maxTxnOpsOk_default (v3compactor.bootCfg_off _ _ _ Hret) hNx Htb Hrb48 HrbN
      (by show c.γ.boot.length ≤ 2 ^ 60; rw [Hγb.1]; exact Hbl) hpfx hΦs ⟨fgp, Hfgp, rfl⟩
      Hdok (peerURLsDir_httpURL _ (memberIdD d i) m.peer Hdok Hdirm) (etcdURLsFit_httpURL m.peer Hpf)
      (etcdURLsFit_httpURL m.client Hcfit) (raftNode.bootCfg_of _ rfl)
      (lease.minTTLCfg_of _ rfl rfl rfl (etcdstart.memberLtOk_of_kvCongr hcg hlt).1
        (etcdstart.memberLtOk_of_kvCongr hcg hlt).2) (by rw [hvsγ]; exact Hbc)
      (memberCfg_tokenOk _ _ _ _ _ _)
      (lease.bootCfg_of_run hslg)
      (bootCfgOk_of _ rfl rfl rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl) rfl hwd HwbN hbind hcbl hhnl
      (hNS ⟨fl, lctx, nh, gs, th, cr⟩ γw γd γf r))
    $$ [Hγa' Hlh Hls Htok HRf HPb Hrauth Hfacts Hsh Hwt Hkvs Hcok' Hrev Hrdn Hlw]
  · rw [show (!ρ.rd.kv.au) = true by rw [hau']; rfl]
    iframe Hγa' Htok Hro HRf HPb Hrauth Hfacts Hsrl Hidc Hpfxi Hidk HNZ0 Hpmint Hrdctx Hsh Hwt Hkvs Hcok' Hrev
      Hrdn Hlw Hkvρ Hnet Hpao Hcci
    isplitl [Hlh Hls]
    · ihave Hlsl : iprop(ghostMapAuth γl (1 : Qp).half (∅ : GMap Bool lease.LessorGV) ∗
          lease.lessorSlot (Gg := hG.goose_globalGS) γl) $$ [Hlh Hls]
      · iframe Hlh Hls
      iExactEq Hlsl; rfl
    isplitr
    · iPkgInit
    isplitr
    · iExactEq Hfg; rfl
    isplitr
    · iExactEq Hflc; rfl
    isplitr
    · iExactEq Hboot; rfl
    isplitr
    · iExactEq Hzlg; rfl
    isplitr
    · ipureintro; exact HEnvOff
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    isplitr
    · ipureintro; exact Henv.underQuota
    isplitr
    · ipureintro; exact Henv.disk
    ipureintro; exact storage.openMmapOk_of_quota_zero _ rfl rfl
  iintro !> %srv %err ⟨-, Hres⟩
  icases Hres with (⟨%Hse, Htok⟩ | ⟨%Herr, Htok, %γA, %ci, %TM, %E, %γrn, %b, %γk, %τ, %at₀, %A', %D', %i0, %h,
    %k0, %γil, %HE, #Hil, HQo, HQs, Hstk, Hwb, Hbg, Hserve, Hsv, Hmon, Hraw, Hrc, Hnm, Htokp, Hslots, #Hli, Hcca, #Hauth, Hkeep⟩)
  · iapply HΦ'
    ileft
    iframe Htok
    ipureintro; exact Hse.2
  -- (#99 walx, 2026-12-19) the corruption checks' resources, from the post's raw materials and serving stock
  -- (`srvCorruptRes_initCheck`): the running monitors' for the row, and the initial check, which borrows a store
  -- token from the stock and gives it back before the row is built
  have hmemOf : v3rpc.memberOf ⟨c.γ, [], W64 0⟩ c.γk ρ.rd := by
    refine ⟨?_, hcg.2.1, hcg.2.2.1, hcg.2.2.2.1⟩
    rw [hraft]
  ihave #Hprt : srvPeerRt srv $$ []
  · icases Hli with ⟨%recs, %ls, %mt, -, #Hinv⟩
    iapply lease.srvInvAt_peerRt $$ Hinv
  ihave #Hcf : CorruptionCheck.srvCheckFacts srv E (dirD d) ⟨c.γ, [], W64 0⟩ c.γk ρ.rd $$ []
  · iunfold CorruptionCheck.srvCheckFacts
    imodintro
    isplitr
    · iPkgInit
    isplitr
    · iexact Hcci
    isplitr
    · iexact Hprt
    isplitr
    · iintro %U %hU
      iapply (hPeers ⟨fl, lctx, nh, gs, th, cr⟩ U hU)
    iapply (hStore ⟨fl, lctx, nh, gs, th, cr⟩ E ρ.rd hmemOf)
  icases CorruptionCheck.srvCorruptRes_initCheck (hCC ⟨fl, lctx, nh, gs, th, cr⟩) srv E (dirD d)
      ⟨c.γ, [], W64 0⟩ c.γk ρ.rd hmemOf $$ [Hraw Hstk] with ⟨Hcres, Hic⟩
  · iframe Hcf Hraw Hstk
  have hLv : srvLevels (GF := etcdDistGF) := by
    unfold srvLevels; rw [h3]; unfold srvLevelK srvRevokeK etcdThreads; omega
  iapply HΦ'
  iright
  isplitr
  · ipureintro; exact Herr
  iframe Htok
  iexists ρ, E₀, γl
  isplitr
  · ipureintro; exact ⟨hcg, trivial⟩
  iright
  iapply Hic
  iintro Hstk
  simp only [Robust.MemberDiskI.built, builtI]
  iapply (hBuiltSel ⟨fl, lctx, nh, gs, th, cr⟩ γw γd γf γil
    (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp)))
  isplitr
  · ipureintro; exact ⟨⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩, hok⟩
  iframe Hil
  iunfold srvMonitorCfg at Hmon
  icases Hmon with ⟨#Hmc, #Hmd, #Hmf, Hlgm, #Hmw⟩
  ihave HmonR : srvMonitorsRun srv E ρ.rd true $$ [Hcres Hstk]
  · iapply (CorruptionCheck.srvMonitorsRun_of_res srv E ρ.rd
      (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp) bch
      rfl rfl (by exact Hct) rfl hLv)
    iframe Hcres Hstk
    isplitr
    · iExactEq Hmc; rfl
    isplitr
    · iExactEq Hmd; rfl
    isplitr
    · iExactEq Hmf; rfl
    isplitr
    · iexact Hfgc
    iExactEq Hmw; rfl
  iunfold builtRF
  iexists γa, γA, ci, TM, E, γrn, b, γk, τ, at₀, A', D', i0, h, k0
  isplitr
  · ipureintro
    refine ⟨rfl, HE.1, HE.2.1, HE.2.2.1, HE.2.2.2.1, ?_, hau'⟩
    rw [HE.2.2.2.2.1]
    exact hmem srv ρ.rd γrn.commit0 (by rw [hraft])
  iframe Hauth HmonR
  have hraftR : ρ.rd.raft.raft = { c.γ with reg := r } := by rw [hraft]
  have ⟨hLkSel, hPrSel⟩ := installedSelection (GF := etcdDistGF) γil ρ.rd k0 ρ.lw γA.ph.ls hlmρ hau'
  iframe HQo HQs Hwb Hserve Hsv Hrc Hnm Htokp Hslots Hli Hcca Hkeep
  isplitl [Hbg]
  · rw [hLkSel, hPrSel, hraftR]
    iExactEq Hbg; rfl
  iunfold srvMonitorCfg
  iframe Hmc Hmd Hmf Hlgm Hmw

/-- **Bind `builtR.selLaw` into `builtRE KS`** at `(stageLink γil, stagePr, some (1/4))`
(no run/Start proof required for arbitrary triples; pairs directly with `StartImageRow.start_of_E` and
`StartLentLinked.wp_StartL_of_run`). -/
theorem builtR_selLaw_of_E (R : ImgR etcdDistGF) (KS : RestartSeams etcdDistGF)
    (hR : ∀ L srv ρ E₀ lg γn idm lm γl,
      R.BuiltR L srv ρ E₀ lg γn idm lm γl = builtRE KS L srv ρ E₀ lg γn idm lm γl)
    (hStartSel : ∀ (L : GooseLocalGS etcdDistGF) (γw γd γf γil : GName) (s : Loc) (c0 : Nat),
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      SrvLent.startOk (hG := hG) ((KS L γw γd γf).modeAt s c0) →
        EtcdServer.Start.spec (GF := etcdDistGF) (hG := hG)
          (some ((KS L γw γd γf).modeAt s c0)) srvStopLeft
          (stageLink γil) stagePr (some (1 : Qp).half.half)) :
    builtR.selLaw R KS := by
  intro L γw γd γf γil cfg srv ρ E₀ lg γn idm lm γl
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro ⟨%Hok, -, Hb⟩
  iunfold builtRF at Hb
  icases Hb with ⟨%γa, %γA, Hb⟩
  have hOk : ∀ s c0, SrvLent.startOk ((KS L γw γd γf).modeAt s c0) := Hok.2 γA
  iapply (builtR_selLinkLaw_of_E R KS hR L γw γd γf cfg srv ρ E₀ lg γn idm lm γl
    (stageLink γil) stagePr (some (1 : Qp).half.half))
  isplitr
  · ipureintro; exact ⟨Hok.1, hOk⟩
  isplitr
  · ipureintro; exact fun s c0 => hStartSel L γw γd γf γil s c0 (hOk s c0)
  iunfold builtRF
  iexists γa, γA
  iExactEq Hb; rfl

/-- **Law (4) at an image for a realization with `R.BuiltR = builtRE KS`**, taking a single
`EtcdServer.Start.spec` at `(stageLink γil, stagePr, some (1/4))`. -/
theorem newServer_law_imageSel_of_E (R : ImgR etcdDistGF) (KS : RestartSeams etcdDistGF)
    (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
    (Hd : d.WellFormed) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (Henv : EtcdEnv d)
    (hSO : Robust.MemberDiskI.StartOk c d bl)
    (hnn : mvcc.api.names_nonempty.law)
    (hCoreSel : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      NewServer.specRCoreSel (GF := etcdDistGF))
    (hNS : ∀ (L : GooseLocalGS etcdDistGF) (γw γd γf r : GName),
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      NodeStartSpecRK (GF := etcdDistGF) { c.γ with reg := r } (memberIdD d i)
        (KS L γw γd γf).Sd (KS L γw γd γf).Pr (KS L γw γd γf).Qo)
    (hImgSel : imgRestartSel.law R KS c d i)
    (hR : ∀ L srv ρ E₀ lg γn idm lm γl,
      R.BuiltR L srv ρ E₀ lg γn idm lm γl = builtRE KS L srv ρ E₀ lg γn idm lm γl)
    (hStartSel : ∀ (L : GooseLocalGS etcdDistGF) (γw γd γf γil : GName) (s : Loc) (c0 : Nat),
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      SrvLent.startOk (hG := hG) ((KS L γw γd γf).modeAt s c0) →
        EtcdServer.Start.spec (GF := etcdDistGF) (hG := hG)
          (some ((KS L γw γd γf).modeAt s c0)) srvStopLeft
          (stageLink γil) stagePr (some (1 : Qp).half.half))
    (hClId : clId.law R c.γ.cl (memberIdD d i))
    (hCfg : cfgOk.law R d i)
    -- (#99 walx, 2026-12-19) `wal.Exist(cfg.WALDir())` before `NewServer` (`server.go` `MainLogger`) at the image:
    -- code's WAL handle read and given back (`walR.Exist.spec`, as `bootstrap.go:77`'s; `X04.restart_wal_exist` at the
    -- member)
    (hEx : ∀ (L : GooseLocalGS etcdDistGF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig), R.cfgOk cfg →
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; walR.Exist.spec R cfg)
    -- (#99 walx, 2026-12-19) the corruption checks: the adapter laws and `InitialCheck.spec`, every member's peer URLs
    -- serving the history's hash answers at any URL map tied to the directory, and the hash storage step (open)
    (hCC : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptChecks.law (GF := etcdDistGF))
    (hPeers : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      ∀ U : w64 → Option (List GoString), (∀ k us, U k = some us → us = dirD d k) →
        ⊢ hkvPeersOk U (CorruptionCheck.hkvMemberAns (GF := etcdDistGF) ⟨c.γ, [], W64 0⟩ c.γk))
    (hStore : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      ∀ (E : apply.AEnv etcdDistGF) (γr : ReadNames), v3rpc.memberOf ⟨c.γ, [], W64 0⟩ c.γk γr →
        ⊢ ∀ h : GoInterface, mvcc.api.hashStoreOk (GF := etcdDistGF) E.γ h -∗
          CorruptionCheck.storageHashOk ⟨c.γ, [], W64 0⟩ c.γk γr (mvcc.api.mvccReaders E.γ 1) h)
    (hFresh : newServerFresh.law (ImgR.IB R) c d bl i) :
    Robust.MemberDiskI.newServer.law (ImgR.IB R) c d bl i :=
  newServer_law_imageSel R KS c d bl i Hd Hcls hb Henv hSO hnn hCoreSel hNS (fun _ => KS) selInstDef hImgSel
    (builtR_selLaw_of_E R KS hR hStartSel) hClId hCfg hEx hCC hPeers hStore hFresh

end law4Sel

end Skel
end etcd_dist
end EtcdGrove
end Perennial
