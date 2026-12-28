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
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Restart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopImage
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.KSwalk
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.NewServerRestartCoreSpec
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.StartImageRow
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.OpenCertRestart
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterStage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvPrFinalize
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CorruptLaws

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

attribute [local instance] GooseGlobalGS.gooseInvGS

end law4Sel

end Skel
end etcd_dist
end EtcdGrove
end Perennial
