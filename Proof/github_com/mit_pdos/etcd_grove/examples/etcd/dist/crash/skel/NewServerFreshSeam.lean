/- Lean-first (no Rocq counterpart).

**The seam of `NewServer`'s first start: `bootstrap`'s contract with the stores' server rows** (G2, d4 hSC M1,
2026-12-11). `bootFreshK_of_walk`: the walk's contract (`bootstrap.specFresh`, G1, `Specs/BootFreshRows.lean`), with the
data store's `dataU.serverRows.law` and the WAL store's `walU.serverRows.law` (`Specs/NewServerFresh.lean`) applied to its
post, gives the seam `bootFreshK.law` that `NewServer.wp_proofFreshCore` calls `bootstrap` through: `bootOkK`'s rows at
the backend open's crash tag, assembled by `bootOkK_of_partsF` (`robust/BootFirstG.lean`). Defs tier: a lemma over the
three hypotheses. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Specs.NewServerFresh
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.BootFirstG

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section seam
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

set_option maxHeartbeats 1600000 in
/-- **The seam from the walk and the stores' server rows** (see the file header). -/
theorem bootFreshK_of_walk (R : ImgR GF) (L : GooseLocalGS GF) (hW : bootstrap.specFresh R L)
    (hD : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩; dataU.serverRows.law R L)
    (hWl : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩; walU.serverRows.law R L) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩; bootFreshK.law R L := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  letI : GooseLocalGS GF := atCtx L
  intro cfg U γ id ctxs N dir Lk Ir img γsd γw γd γc γt γa γp γs d0 hF hid hctx hdir hmem hok
  subst hid hctx hdir
  letI : MemStorReg GF := ⟨γ.reg⟩
  iintro %Φ ⟨#Hpkg, Htok, #Hnet, Hws, Hds, #Hmi, Hbp, %Hpure, #Hzlg, Hfg, %Hvoff, #Hro, Hrauth, #Htp, HLB, HIr⟩ HΦ
  iapply wp_fupd
  iapply (hW cfg U γ N Lk Ir γw γd γc γt γa γp γs d0 hF) $$ [Htok Hws Hds Hbp Hfg Hrauth HLB HIr]
  · iframe Hpkg Htok Hnet Hws Hds Hmi Hbp Hzlg Hfg Hro Hrauth Htp HLB HIr
    ipureintro; exact ⟨Hpure, Hvoff⟩
  inext
  iintro %b %err ⟨Htok, Hpost⟩
  icases Hpost with (%Herr | ⟨%Herr, %bs, %sto, %bw, %bc, %bv, %bkl, %h, %ss, %be, Hb, Hsto, Hbw, Hbc, Hbv,
    %Hrec, #Hprt, Hrr, Hcr, HclBe, Hfin, Hds, Hbk, Hsn, #Hss, Hwh, HwA, #H0⟩)
  · imodintro
    iapply HΦ
    iframe Htok
    ileft; ipureintro; exact Herr
  obtain ⟨Hbkl, Hwrec, Hssq⟩ := Hrec
  imod (hD cfg γ N Lk Ir img γsd γd bkl be ss) $$ Hds Hbk Hfin Hsn with
    ⟨%bk, %γA, %cil, %d, %D, %i0, %Hdd, Hbkpt, Hrows, Hnew, HrDirs, Hsnap, Hds, Hbk⟩
  obtain ⟨Hbe, HbD⟩ := Hdd
  subst Hbe
  imod (hWl cfg (bootGo.id cfg U) (bootGo.cid U cfg.InitialClusterToken') γw h) $$ Hwh HwA with
    ⟨%hw, HwL, Harea, Hlend, Hho, HwA⟩
  iunfold bootRaftRows at Hrr
  icases Hrr with ⟨Hrb, %Hvs, %hlog⟩
  iunfold bootClusterRows at Hcr
  iNamed Hcr
  obtain ⟨Hnid, Hrm⟩ := Hbc
  imodintro
  iapply HΦ
  iframe Htok
  iright
  isplitr
  · ipureintro; exact Herr
  iexists i0, hw, bootGo.cid U cfg.InitialClusterToken'
  iframe Hlend Hds HwA H0 Hsnap
  isplitr [Hho Hbk]
  rotate_left
  · iexists h, bkl; iframe Hho Hbk
  obtain ⟨-, -, Hw', -⟩ := Hwrec
  rw [← Hbkl, ← Hssq] at *
  iapply (bootOkK_of_partsF cfg U γ N b bs sto bk bw bc bv γA cil d D i0 hw Hvs hlog hmem hok Hnid Hrm HbD Lk Ir)
  rw [Hw']
  iframe Hb Hsto Hbkpt Hbw Hbc Hbv Hprt HwL Harea Hss Hrb Hrows Hnew HrDirs
  iunfold bootClusterDone
  iframe Hcl Hrc Hrcd Hcid Hclg Hvcn Hmembers HclBe Hmem
  ipureintro; exact Hclnn

end seam

end Skel
end etcd_dist
end EtcdGrove
end Perennial
