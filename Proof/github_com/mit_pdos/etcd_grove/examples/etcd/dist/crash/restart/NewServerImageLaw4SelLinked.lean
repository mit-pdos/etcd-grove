/- Lean-first (no Rocq counterpart).

**The selected restart's `Start` at a quarter of `cur`, linked** (zeldovich-4; codex-1 #92 7692260028): the run caller at
the selected link. `run` takes the two `applyAll` jobs at its link, raw-map predicate and share
(`StartLentLinked.wp_runL_of_jobs`'s `hAB`/`hAS`); at `(stageLink γil, stagePr, some (1/4))` the batch is
`selectedBatchWQ` (no assumed `hNormal`) and the snapshot arm `selectedSnapWQ` over the crash arm of `applySnapshot` at
the same instance, the one input still missing (`hSnapSel`, codex-1's selected producer: stated as a hypothesis here).
That gives `Start.spec` at the selected instance (`wp_StartL_of_run`) at every mode of the ticket seam the backend open
chose (`builtRE`'s `T`, ledger 2026-12-14 "The restart built row binds its ticket seam"), and so, through
`NewServerImageLaw4Sel.newServer_law_imageSel` at those `tickets`, `Robust.MemberDiskI.newServer.law` (the parent).
The default path (`wp_StartL`, `newServer_law_image`) is untouched. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.NewServerImageLaw4Sel
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterStageLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StartLentLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CorruptLaws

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
theorem EtcdServer.wp_StartSelWQ [HasExt reflectExt] (γil : GName) (L : SrvLent GF) {Inst : SrvStore GF → Prop}
    (hok : L.startOkI Inst)
    (hSnap : EtcdServer.applySnapshot.specSnapM (GF := GF) (hG := hG) (some L) (stageLink γil)
      (some (1 : Qp).half.half) stagePr Inst)
    -- (#99 boot6) with the pool, `CompactHashCheck`'s spec (not linked yet)
    (pool : Bool := false)
    (hCHC : pool = true → corruptionChecker.CompactHashCheck.spec (GF := GF) (hG := hG) := by intro h; cases h) :
    EtcdServer.Start.spec (GF := GF) (hG := hG) (some L) srvStopLeft (stageLink γil) stagePr
      (some (1 : Qp).half.half) pool :=
  EtcdServer.wp_StartL_of_run (stageLink γil) stagePr L (some (1 : Qp).half.half)
    (EtcdServer.wp_runL_of_jobs (stageLink γil) stagePr L (some (1 : Qp).half.half)
      (selectedBatchWQ γil L hok) (selectedSnapWQ γil L hok.2.2 hSnap)) pool hCHC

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

/-- The selected restart's mode at the ticket seam `tickets γA` the backend open chose (`builtRE`'s `T`). -/
abbrev selMode (KS : RestartSeams etcdDistGF) (tickets : ApplyNames → RestartSeams etcdDistGF)
    (L : GooseLocalGS etcdDistGF) (γw γd γf : GName) (γA : ApplyNames) (s : Loc) (c0 : Nat) : SrvLent etcdDistGF :=
  ((KS L γw γd γf).withTickets (tickets γA L γw γd γf)).modeAt s c0

/-- **The crash arm of `applySnapshot` at the selected instance, at every ticket mode** (`hSnapSel`, the one assumed
input; codex-1's selected producer). -/
abbrev snapSel.law (KS : RestartSeams etcdDistGF) (tickets : ApplyNames → RestartSeams etcdDistGF)
    (Inst : SelInst (GF := etcdDistGF) := selInstDef) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF) (γw γd γf γil : GName) (γA : ApplyNames) (s : Loc) (c0 : Nat),
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    SrvLent.startOkI (hG := hG) (Inst γA L γw γd γf) (selMode KS tickets L γw γd γf γA s c0) →
      EtcdServer.applySnapshot.specSnapM (GF := etcdDistGF) (hG := hG)
        (some (selMode KS tickets L γw γd γf γA s c0)) (stageLink γil) (some (1 : Qp).half.half) stagePr
        (Inst γA L γw γd γf)

/-- **`Start` at `(stageLink γil, stagePr, some (1/4))` at every ticket mode**, from `snapSel.law`. -/
theorem startSel_of_snapSel [HasExt reflectExt] (KS : RestartSeams etcdDistGF) (tickets : ApplyNames → RestartSeams etcdDistGF)
    {Inst : SelInst (GF := etcdDistGF)} (hSnapSel : snapSel.law KS tickets Inst) :
    ∀ (L : GooseLocalGS etcdDistGF) (γw γd γf γil : GName) (γA : ApplyNames) (s : Loc) (c0 : Nat),
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      SrvLent.startOkI (hG := hG) (Inst γA L γw γd γf) (selMode KS tickets L γw γd γf γA s c0) →
        EtcdServer.Start.spec (GF := etcdDistGF) (hG := hG)
          (some (selMode KS tickets L γw γd γf γA s c0)) srvStopLeft
          (stageLink γil) stagePr (some (1 : Qp).half.half) :=
  fun L γw γd γf γil γA s c0 hok =>
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    EtcdServer.wp_StartSelWQ γil _ hok (hSnapSel L γw γd γf γil γA s c0 hok)

/-- (#99 walx, 2026-12-19) **`startSel_of_snapSel` with the pool** (the restart rows' `srvMonitorsRun … true`). -/
theorem startSel_of_snapSelPool [HasExt reflectExt] (KS : RestartSeams etcdDistGF) (tickets : ApplyNames → RestartSeams etcdDistGF)
    {Inst : SelInst (GF := etcdDistGF)} (hSnapSel : snapSel.law KS tickets Inst)
    -- (#99 walx, 2026-12-19) `Start` with the pool (the restart row's): `CompactHashCheck`'s spec
    (hCHC : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      corruptionChecker.CompactHashCheck.spec (GF := etcdDistGF)) :
    ∀ (L : GooseLocalGS etcdDistGF) (γw γd γf γil : GName) (γA : ApplyNames) (s : Loc) (c0 : Nat),
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      SrvLent.startOkI (hG := hG) (Inst γA L γw γd γf) (selMode KS tickets L γw γd γf γA s c0) →
        EtcdServer.Start.spec (GF := etcdDistGF) (hG := hG)
          (some (selMode KS tickets L γw γd γf γA s c0)) srvStopLeft
          (stageLink γil) stagePr (some (1 : Qp).half.half) true :=
  fun L γw γd γf γil γA s c0 hok =>
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    EtcdServer.wp_StartSelWQ γil _ hok (hSnapSel L γw γd γf γil γA s c0 hok) true (fun _ => hCHC L)

/-- **`builtR.selLaw` at the ticket seam, into `builtRE KS`** (ledger 2026-12-14 "The restart built row binds its ticket
seam"): `builtR_selLinkLawT_of_E` at `(stageLink γil, stagePr, some (1/4))` and `T := fun γA => tickets γA L γw γd γf`,
with `Start` at every ticket mode. At `tickets := fun _ => KS` it is `builtR_selLaw_of_E`. -/
theorem builtR_selLawT_of_E (R : ImgR etcdDistGF) (KS : RestartSeams etcdDistGF)
    (hR : ∀ L srv ρ E₀ lg γn idm lm γl,
      R.BuiltR L srv ρ E₀ lg γn idm lm γl = builtRE KS L srv ρ E₀ lg γn idm lm γl)
    (tickets : ApplyNames → RestartSeams etcdDistGF) (Inst : SelInst (GF := etcdDistGF))
    (hStartSel : ∀ (L : GooseLocalGS etcdDistGF) (γw γd γf γil : GName) (γA : ApplyNames) (s : Loc) (c0 : Nat),
      letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      SrvLent.startOkI (hG := hG) (Inst γA L γw γd γf) (selMode KS tickets L γw γd γf γA s c0) →
        EtcdServer.Start.spec (GF := etcdDistGF) (hG := hG)
          (some (selMode KS tickets L γw γd γf γA s c0)) srvStopLeft
          (stageLink γil) stagePr (some (1 : Qp).half.half) true) :
    builtR.selLaw R KS tickets Inst := by
  intro L γw γd γf γil cfg srv ρ E₀ lg γn idm lm γl
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro ⟨%Hok, -, Hb⟩
  iapply (builtR_selLinkLawT_of_E R KS hR L γw γd γf cfg srv ρ E₀ lg γn idm lm γl
    (stageLink γil) stagePr (some (1 : Qp).half.half) (fun γA => tickets γA L γw γd γf)
    (fun γA => Inst γA L γw γd γf))
  isplitr
  · ipureintro; exact Hok
  isplitr
  · ipureintro; exact fun γA s c0 => hStartSel L γw γd γf γil γA s c0 (Hok.2 γA s c0)
  iexact Hb

/-- **Law (4) at an image at the selected instance and its ticket seam, linked**: `newServer_law_imageSel` at
`tickets`, its built-row law `builtR_selLawT_of_E` with `Start` from `startSel_of_snapSel`; the one assumed input is
`snapSel.law KS tickets`. -/
theorem newServer_law_imageSel_linked [HasExt reflectExt] (R : ImgR etcdDistGF) (KS : RestartSeams etcdDistGF)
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
    (hR : ∀ L srv ρ E₀ lg γn idm lm γl,
      R.BuiltR L srv ρ E₀ lg γn idm lm γl = builtRE KS L srv ρ E₀ lg γn idm lm γl)
    (hSnapSel : snapSel.law KS tickets Inst)
    (hClId : clId.law R c.γ.cl (memberIdD d i))
    (hCfg : cfgOk.law R d i)
    -- (#99 walx, 2026-12-19) the image's `wal.Exist` step (`newServer_law_imageSel`'s `hEx`)
    (hEx : ∀ (L : GooseLocalGS etcdDistGF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig), R.cfgOk cfg →
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; walR.Exist.spec R cfg)
    -- (#99 walx, 2026-12-19) the #99 premises, bundled (`CorruptionCheck.corruptLinks.law`, dist/CorruptLaws.lean)
    (hCK : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF))
    (hFresh : newServerFresh.law (ImgR.IB R) c d bl i) :
    Robust.MemberDiskI.newServer.law (ImgR.IB R) c d bl i :=
  newServer_law_imageSel R KS c d bl i Hd Hcls hb Henv hSO hnn hCoreSel hNS tickets Inst hImgSel
    (builtR_selLawT_of_E R KS hR tickets Inst (startSel_of_snapSelPool KS tickets hSnapSel (fun L => (hCK L).2.1))) hClId hCfg hEx hCK hFresh

end law4SelLinked

end Skel
end etcd_dist
end EtcdGrove
end Perennial
