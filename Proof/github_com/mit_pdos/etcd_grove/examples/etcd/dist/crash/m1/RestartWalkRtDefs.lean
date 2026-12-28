/- Lean-first (no Rocq counterpart).

**Saved-CI selected-owner restart consumer (`imgRestartSelRt.law`, `NewServer.specRCoreSelRt`,
`builtRFRt`, `builtR.selLawRt`, `newServer_law_imageSelRt`)**:
connects the saved-CI restart opener (`ciSaved gBoot`, `bootSeal`, `rtMeta`, `srvPrI`, `ilCertI`)
all the way from `bootstrap(cfg)` (`RestartHypsPrQTM` -> `bootContractRCQ` via `restartWalk_adapterQS`)
through `NewServer(cfg)` (`NewServer.specRCoreSelRt` -> `srvBuiltRCL` at `ciSavedAt gBoot`, `rtMeta`,
`savedHookQ (1/4)`, `srvPrI`, `writerLink`, `some (1/4)`) to `Robust.MemberDiskI.newServer.law`,
preserving all existing default and plain selected restart definitions untouched.

Defs tier. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.NewServerImageLaw4Sel
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.NewServerRestartCoreSelRtSpec
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CorruptLaws
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.CorruptRowsRt

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
  go_etcd_io.etcd.server.v3.etcdserver.cindex

namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur)

section law4SelRt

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

/-- **Saved-CI selected-owner restart walk conclusion** (`imgRestartSel.law` at `bootContractRCQ` with
`CIPs := ciSaved`, `TMs := rtMeta`, `Sel := fun i _ k => ∃ g tag, bootSeal g i ∗ k g tag`,
`Pr := srvPrI`, `HkOk := srvHkRowPropI`, and quarter-share `qo := some (1/4)`). -/
abbrev imgRestartSelRt.law (R : ImgR etcdDistGF) (KS : RestartSeams etcdDistGF)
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
        (fun γA => srvPrI { ρo.rd with raft := ⟨{ c.γ with reg := r }, [], W64 0⟩ } c.γ.boot.length γA.ph.ls)
        (fun Lk => iprop(⌜∃ lw γl, Lk = writerLink (srvLink { c.γ with reg := r } lw) { ρo.rd with raft := ⟨{ c.γ with reg := r }, [], W64 0⟩ } c.γ.boot.length γl⌝))
        (fun γA P Hk =>
          (⊢ iprop(□ (∀ (S : backend.Data) (mm : MetaCI), ⌜metaIs S mm⌝ -∗
            □ ilCertI { ρo.rd with raft := ⟨{ c.γ with reg := r }, [], W64 0⟩ } c.γ.boot.length (uint.nat γA.m0.1) (backend.rbData P S) mm.1 -∗ □ Hk S))) ∧
          (⊢ iprop(□ (∀ (st1 st' : backend.BSess), ⌜hookLastStep st1 st'⌝ -∗ □ Hk st1.S -∗ □ Hk st'.S))))
        (some (1 : Qp).half.half) (fun γA => tickets γA L γw γd γf)
        (CIPs := fun g γA => ciSaved g { c.γ with reg := r }.cl γA)
        (TMs := rtMeta { c.γ with reg := r }.cl)
        (Sel := fun i _ k => iprop(∃ g tag, bootSeal g i ∗ k g tag)) ∗
      Rf ∗ (KS L γw γd γf).Pb ∗
        ∀ γA : ApplyNames, restartFactsLaw ((KS L γw γd γf).withTickets (tickets γA L γw γd γf))
          cfg { c.γ with reg := r } (memberIdD d i)

attribute [local instance] GooseGlobalGS.gooseInvGS

end law4SelRt

end Skel
end etcd_dist
end EtcdGrove
end Perennial
