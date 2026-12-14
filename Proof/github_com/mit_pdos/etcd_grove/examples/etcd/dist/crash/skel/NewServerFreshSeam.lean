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

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyThreadQ

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section parts
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [MemStorReg GF]

/-- **`bootOkK_of_partsF` at `bootOkKP`** (`robust/BootFirstG.lean:196`, copied; the backend record's field read-only). -/
theorem bootOkKP_of_partsF (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (N : Nat) (b : Loc) (bs : bootstrappedServer) (sto : bootstrappedStorage)
    (bk : bootstrappedBackend) (bw : bootstrappedWAL) (bc : bootstrappedCluster)
    (bv : bootstrappedRaft) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (D : backend.Data) (i0 : Fs.Ino)
    (h : WalH GF)
    (hvs : γ.vs = bootGo.ps U cfg.InitialClusterToken')
    (hlog : srvBootLogOk (bootGo.ps U cfg.InitialClusterToken') γ.boot)
    (hmem : memBoot γ.boot = bootGo.memMap U cfg.InitialClusterToken')
    (hok : bootGo.membersOk cfg U) (hid : bc.nodeID' = bootGo.id cfg U)
    (hrm : bc.remotes' = slice.nil) (hD : bootBackendData γA d D) (Lk : TLink GF)
    (Ir : backend.BNames → IProp GF) {rd : Bool}
    -- (I-B, I-L; G1, D67 lead 18) the batch lock's installed resource, indexed by the apply names
    (Pr : ApplyNames → GMap GoString backend.BktData → IProp GF)
    (X : ApplyNames → mvcc.KBReal → (backend.Data → IProp GF) → IProp GF := fun _ _ _ => iprop(True))
    (q : Qp := (1 : Qp).half) :
    (b ↦ bs : IProp GF) ∗ bs.storage' ↦ sto ∗ sto.backend' ↦□ bk ∗ sto.wal' ↦ bw ∗ bs.cluster' ↦ bc ∗
      bs.raft' ↦ bv ∗
      transport.peerRtOk bs.prt' ∗
      wal.bootOkL cfg (bootGo.id cfg U) (bootGo.cid U cfg.InitialClusterToken') bw.w' h ∗
      walAreaHeld h.toWalA 1 ∗
      snap.isSnapshotter bs.ss' (config.snapDirOf cfg.DataDir') ∗
      bootRaftBuilt cfg U bv ∗ bootClusterDone U cfg bc.cl' d.be ∗
      bootBackendRowsQ cfg bk γA q cil d γ.cl (Lk := Lk) (rd := rd)
        (Hp := iprop(∃ J : Fs.Ino, backend.bPathQ d.γB.db (config.backendPathOf cfg.DataDir') srvRowShare J)) ∗
      (∃ Hk : backend.Data → IProp GF, backend.newPostKM d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
        (fun γB => batchLockInv γA (metaTMR γ.cl γA.ph γB d.P (Ir γB) (fun _ => iprop(True)))) (bootLeft N) d.be
        (bootGo.withMemBkts D) (some i0) (fun _ => Pr γA) (fun _ => Hk) ∗ X γA d Hk) ∗
      -- (claim tie step 4) the apply thread's half of the backend's claim ghost (`bootOkKP`'s `Hck`)
      dghostVar γA.ph.ck (DFrac.own (1 : Qp).half) (W64 0) ∗
      dataHalfKA cfg.DataDir' ⊢
    bootOkKP cfg γ (bootGo.id cfg U) (bootGo.ctxs U cfg.InitialClusterToken') N
      (bootGo.dir U cfg.InitialClusterToken') b (some i0) d.γB (Lk := Lk) (Ir := Ir) (hw := some h) (rd := rd)
      (Pr := Pr) (X := X) (q := q) := by
  obtain ⟨hm0, hrk0, hkv, hdr, hme⟩ := bootBackendData_withMemBkts γA d D hD
  obtain ⟨-, hnd, hnz, hin⟩ := hok
  iintro ⟨Hb, Hsto, #Hbk, Hbw, Hbc, Hbv, #Hprt, HwL, Harea, #Hss, Hr, Hcl, Hbe, Hnew, Hck, HrDirs⟩
  iunfold bootRaftBuilt at Hr
  iNamed Hr
  iunfold bootClusterDone at Hcl
  iNamed Hcl
  iunfold bootBackendRowsQ at Hbe
  iNamed Hbe
  ihave #Hrms : bc.remotes' ↦*□ ([] : List Loc) $$ []
  · rw [hrm]; iapply ownSlice_nil
  ihave Hwal : iprop(∃ h' : WalH GF, ⌜(some h : Option (WalH GF)) = none ∨ some h = some h'⌝ ∗
      wal.bootOkL cfg (bootGo.id cfg U) (bootGo.cid U cfg.InitialClusterToken') bw.w' h' ∗
      (∃ qp, walAreaHeld h'.toWalA qp)) $$ [HwL Harea]
  · iexists h; iframe HwL; isplitr
    · ipureintro; exact Or.inr rfl
    · iexists 1; iexact Harea
  iunfold bootOkKP
  iexists bs, sto, bk, bw, bc, bv, cv, lok, γs, pv, bootGo.ps U cfg.InitialClusterToken', [],
    bootGo.cid U cfg.InitialClusterToken', cil, γA, d, bootGo.withMemBkts D
  isplitr
  · ipureintro; rfl
  rw [hmem]
  iframe Hb Hsto Hbk Hbw Hbc Hbv Hwal Hss Hc Hlok Hreg Hrauth Hmlock Hlog0 Hend Hsnone
    Hfresh Hpeers Hctx Hcl Hrc Hrcd Hcid Hclg Hvcn Hrms Hmembers HclBe Hmem HisCI HbtEnd
    Hcons Hbh Hthr Happ Hown Hrt HmetaB HmetaSnap HhkAt Hnew Hck Hlate Hpath Hbfile Hsmeta HrDirs
  obtain ⟨hcfg, hhb, hlg, hcid⟩ := Hraft
  isplitr
  · iexact Hprt
  isplitr
  · ipureintro
    exact ⟨hcfg, hhb, hlg, hcid, hnd, hnz, by rw [hcid]; exact hin, hvs, hlog⟩
  isplitr
  · ipureintro; exact Hγsz
  isplitr
  · ipureintro; exact hid
  isplitr
  · iapply BigSepL.bigSepL_nil.2; itrivial
  isplitr
  · ipureintro; rfl
  isplitr
  · ipureintro; exact Hclnn
  isplitr
  · ipureintro; exact Hci
  isplitr
  · ipureintro; exact HγB
  isplitr
  · ipureintro; exact Hbe
  isplitr
  · ipureintro; exact ⟨hm0, hrk0⟩
  isplitr
  · ipureintro; exact hkv
  isplitr
  · ipureintro; exact hdr
  ipureintro; exact hme

end parts

section seam
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

set_option maxHeartbeats 1600000 in
/-- **The seam from the walk and the stores' server rows** (see the file header). -/
theorem bootFreshK_of_walk (R : ImgR GF) (L : GooseLocalGS GF) (hW : bootstrap.specFresh R L)
    (rd : Bool) (hD : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩; dataU.serverRows.law R L rd)
    (hWl : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩; walU.serverRows.law R L)
    (hDC : (R.FD L).cl = R.cl) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩; bootFreshK.law R L rd := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  letI : GooseLocalGS GF := atCtx L
  intro _ _ cfg U γ id ctxs N dir Lk γr k0 Ir img γsd γw γd γc γt γa γp γs d0 hcfg hdn hRcl hF hid hctx hdir hmem _ _ _
  subst hid hctx hdir
  letI : MemStorReg GF := ⟨γ.reg⟩
  iintro %Φ ⟨#Hpkg, Htok, #Hnet, Hws, Hds, #Hmi, Hbp, %Hpure, #Hzlg, Hfg, %Hvoff, #Hro, Hrauth, #Htp, #Hol, HLB, HIr⟩ HΦ
  iapply wp_fupd
  iapply (hW cfg U γ N Lk γr k0 Ir γw γd γc γt γa γp γs d0 hcfg (hDC.trans hRcl) hF) $$ [Htok Hws Hds Hbp Hfg Hrauth HLB HIr]
  · iframe Hpkg Htok Hnet Hws Hds Hmi Hbp Hzlg Hfg Hro Hrauth Htp Hol HLB HIr
    ipureintro; exact ⟨Hpure, Hvoff⟩
  inext
  iintro %b %err ⟨Htok, Hpost⟩
  icases Hpost with (%Herr | ⟨%Herr, %bs, %sto, %bw, %bc, %bv, %bkl, %h, %ss, %be, Hb, Hsto, Hbw, Hbc, Hbv,
    %Hrec, #Hprt, Hrr, Hcr, HclBe, Hfin, Hds, Hbk, Hsn, #Hss, Hwh, HwA, #H0⟩)
  · imodintro
    iapply HΦ
    iframe Htok
    ileft; ipureintro; exact Herr
  obtain ⟨Hbkl, Hwrec, Hssq, hok⟩ := Hrec
  imod (hD cfg γ.cl N Lk γr k0 Ir img γsd γd bkl be ss hcfg hdn) $$ Hds Hbk Hfin Hsn with
    ⟨%bk, %γA, %cil, %d, %D, %i0, %Hdd, Hbkpt, Hrows, Hnew, Hck, HrDirs, Hsnap, Hds⟩
  obtain ⟨Hbe, HbD⟩ := Hdd
  subst Hbe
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
  -- (WAL r3) the WAL's rows at the caller's `notCrashed`
  iintro Hnc
  imod (hWl cfg (bootGo.id cfg U) (bootGo.cid U cfg.InitialClusterToken') γw h hcfg) $$ Hnc Hwh HwA with
    ⟨Hnc, %hw, HwL, Harea, Hlend, Hho, HwA⟩
  imodintro
  iframe Hnc
  iexists i0, hw, bootGo.cid U cfg.InitialClusterToken', d.γB
  iframe Hlend Hds HwA H0 Hsnap
  isplitr [Hho]
  rotate_left
  · iexists h; iframe Hho
  obtain ⟨-, -, Hw', -⟩ := Hwrec
  rw [← Hbkl, ← Hssq] at *
  iapply (bootOkKP_of_partsF cfg U γ N b bs sto bk bw bc bv γA cil d D i0 hw Hvs hlog hmem hok Hnid Hrm HbD Lk Ir (rd := rd) (q := (none : Option Qp).getD (1 : Qp).half)
    (fun γA => srvPr γr k0 γA.ph.ls)
    (fun γA d Hk => iprop(srvHkRow γA d.P γr k0 Hk ∗ ∃ bkl : Loc,
      srvAlarmK γA d (batchLockInv γA (metaTMR γ.cl γA.ph d.γB d.P (Ir d.γB) (fun _ => iprop(True)))) γr k0
        ((R.FD L).backendHoU γd bkl Lk Ir cfg d.γB i0))))
  rw [Hw']
  iframe Hb Hsto Hbkpt Hbw Hbc Hbv Hprt HwL Harea Hss Hrb Hck HrDirs
  isplitr [Hrows Hnew]
  · iunfold bootClusterDone
    iframe Hcl Hrc Hrcd Hcid Hclg Hvcn Hmembers HclBe Hmem
    ipureintro; exact Hclnn
  isplitl [Hrows]
  · iExactEq Hrows; rfl
  icases Hnew with ⟨%Hk, Hnew, #HkR, HaK⟩
  iexists Hk
  iframe Hnew HkR
  iexists sto.backend'
  iexact HaK

end seam

end Skel
end etcd_dist
end EtcdGrove
end Perennial
