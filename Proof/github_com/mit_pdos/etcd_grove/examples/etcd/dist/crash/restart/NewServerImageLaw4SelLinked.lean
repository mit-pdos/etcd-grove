/- Lean-first (no Rocq counterpart).

**The selected restart's `Start` at a quarter of `cur`, linked** (zeldovich-4; codex-1 #92 7692260028): the run caller at
the selected link. `run` takes the two `applyAll` jobs at its link, raw-map predicate and share
(`StartLentLinked.wp_runL_of_jobs`'s `hAB`/`hAS`); at `(stageLink γil, stagePr, some (1/4))` the batch is
`selectedBatchWQ` (no assumed `hNormal`) and the snapshot arm `selectedSnapWQ` over the crash arm of `applySnapshot` at
the same instance, the one input still missing (`hSnapSel`, codex-1's selected producer: stated as a hypothesis here).
That gives `Start.spec` at the selected instance (`wp_StartL_of_run`), which is `hStartSel` of
`NewServerImageLaw4Sel.newServer_law_imageSel_of_E`, and so `Robust.MemberDiskI.newServer.law` (the parent).
The default path (`wp_StartL`, `newServer_law_image`) is untouched. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.NewServerImageLaw4Sel
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterStageLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StartLentLinked

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]

/-- **`Start` at the selected link, its raw-map predicate and a quarter of `cur`**: `run`'s jobs are `selectedBatchWQ`
and `selectedSnapWQ`; the only assumption is the crash arm of `applySnapshot` at that instance (`hSnap`). -/
theorem EtcdServer.wp_StartSelWQ (γil : GName) (L : SrvLent GF) (hok : L.startOk)
    (hSnap : EtcdServer.applySnapshot.specSnapM (GF := GF) (hG := hG) (some L) (stageLink γil)
      (some (1 : Qp).half.half) stagePr) :
    EtcdServer.Start.spec (GF := GF) (hG := hG) (some L) srvStopLeft (stageLink γil) stagePr
      (some (1 : Qp).half.half) :=
  EtcdServer.wp_StartL_of_run (stageLink γil) stagePr L (some (1 : Qp).half.half)
    (EtcdServer.wp_runL_of_jobs (stageLink γil) stagePr L (some (1 : Qp).half.half)
      (selectedBatchWQ γil L hok) (selectedSnapWQ γil L hok.2.2 hSnap))

end linked

namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section law4SelLinked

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

/-- **`newServer_law_imageSel_of_E`'s `hStartSel`, linked**: `Start` at `(stageLink γil, stagePr, some (1/4))` at every
mode of the seams, from the crash arm of `applySnapshot` at that instance (`hSnapSel`, the one assumed input). -/
theorem startSel_of_snapSel (KS : RestartSeams etcdDistGF)
    (hSnapSel : ∀ (L : GooseLocalGS etcdDistGF) (γw γd γf γil : GName) (s : Loc) (c0 : Nat),
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      SrvLent.startOk (hG := hG) ((KS L γw γd γf).modeAt s c0) →
        EtcdServer.applySnapshot.specSnapM (GF := etcdDistGF) (hG := hG)
          (some ((KS L γw γd γf).modeAt s c0)) (stageLink γil) (some (1 : Qp).half.half) stagePr) :
    ∀ (L : GooseLocalGS etcdDistGF) (γw γd γf γil : GName) (s : Loc) (c0 : Nat),
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      SrvLent.startOk (hG := hG) ((KS L γw γd γf).modeAt s c0) →
        EtcdServer.Start.spec (GF := etcdDistGF) (hG := hG)
          (some ((KS L γw γd γf).modeAt s c0)) srvStopLeft
          (stageLink γil) stagePr (some (1 : Qp).half.half) :=
  fun L γw γd γf γil s c0 hok =>
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    EtcdServer.wp_StartSelWQ γil _ hok (hSnapSel L γw γd γf γil s c0 hok)

/-- **Law (4) at an image at the selected instance, linked**: `newServer_law_imageSel_of_E` with its `Start` from
`startSel_of_snapSel`; in place of `hStartSel`, only the crash arm of `applySnapshot` at the instance (`hSnapSel`). -/
theorem newServer_law_imageSel_linked (R : ImgR etcdDistGF) (KS : RestartSeams etcdDistGF)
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
    (hSnapSel : ∀ (L : GooseLocalGS etcdDistGF) (γw γd γf γil : GName) (s : Loc) (c0 : Nat),
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      SrvLent.startOk (hG := hG) ((KS L γw γd γf).modeAt s c0) →
        EtcdServer.applySnapshot.specSnapM (GF := etcdDistGF) (hG := hG)
          (some ((KS L γw γd γf).modeAt s c0)) (stageLink γil) (some (1 : Qp).half.half) stagePr)
    (hClId : clId.law R c.γ.cl (memberIdD d i))
    (hCfg : cfgOk.law R d i)
    (hFresh : newServerFresh.law (ImgR.IB R) c d bl i) :
    Robust.MemberDiskI.newServer.law (ImgR.IB R) c d bl i :=
  newServer_law_imageSel_of_E R KS c d bl i Hd Hcls hb Henv hSO hnn hCoreSel hNS hImgSel hR
    (startSel_of_snapSel KS hSnapSel) hClId hCfg hFresh

end law4SelLinked

end Skel
end etcd_dist
end EtcdGrove
end Perennial
