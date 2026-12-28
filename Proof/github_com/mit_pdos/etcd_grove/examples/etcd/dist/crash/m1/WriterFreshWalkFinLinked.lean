/- The first membership bucket write keeps the phase and all reserved shares. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterFreshWalkRowsLinked

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000
set_option synthInstance.maxSize 4096
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (atCtxD dataBkPath)
open go_etcd_io.etcd.server.v3.etcdserver.cindex

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] [HasExt idIssueExt]



/-- `dataU.Finalize_freshWalk` for any predicate of the error (p2-su-err). -/
theorem dataU.Finalize_freshWalkErr (Er : GoInterface → IProp GF) [HasExt reflectExt] (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (lw γl gr : GName) (γs : srvApi.KVSNames) (WLb : GName → Nat → IProp GF)
    [∀ γf j, Timeless (WLb γf j)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hVMLC : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; membership.ValidateMaxLearnerConfig.specErr Er (GF := GF)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    dataU.Finalize.specErr Er (freshWalkData c img eqD p L lw γl gr γs WLb) cfg := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  intro U c' s bc sto bw γd bkl Lk γr k0 Ir hsb hhw hmok hinit hid
  subst hsb
  simp only [freshWalkData, FDB]
  iintro %Φ ⟨#Hpkg, #Hzlg, Hc, Hs, Hw, Hcb, HO, HU, Hpf⟩ HΦ
  iunfold freshWalkRows at HU
  isimp only [Bool.false_eq_true, ↓reduceIte] at HU
  icases HU with ⟨%γf, %g, %γo, %i0, %r, %γc, %ρ, %γA, %gBoot, %bk, %cil, %d, %D, %gic, %gout, %Hk,
    #Hbd, %hgn, #HDS, Hv, HC, #Hmove, Htmp, Hlwh, #Hseal, #Hbk, %hp, Hrows, Hck, Hhalf, %hHkRel, Hphase,
    #HBS, #HSC, Hleft, Hreserve, Hpl, Hrb, Hrd, Hdl, Hhv, Hsr, Hclaim, Hok, Hwb⟩
  iunfold preFinB_U at Hpf
  icases Hpf with ⟨%γf0, %g0, #Hbd0, %hgn0, Hpf0⟩
  ihave %heqf := bornPinD_agree γd γf γf0 $$ Hbd Hbd0
  subst heqf
  obtain rfl : g = g0 := gnAtB_agree hgn hgn0
  iunfold bkCloseBG at HC
  icases HC with ⟨%bk', %P', %W', %Pk', %Pr', %be', %t', #Hbk', %Hbe', #HB', #HSC', Hopen⟩
  iunfold bootBackendRowsQGTM at Hrows
  icases Hrows with ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, %hbe, H14, H15, Hpath, H17⟩
  icases Hpath with ⟨#Hci, Hbp⟩
  have ⟨_, _, _, _, _, _, _, _, _, _, _, hm, hmr, hcl⟩ := hbe
  let BQ : BNames → w64 → IProp GF := fun _ _ => iprop(True)
  let Pk := batchLockInv γA (freshClaimRow p.cl none lw Ir BQ γA.ph d.γB d.P (Ir d.γB) (BQ d.γB))
  let Pkh := batchLockInv γA (heldClaimRow (freshRtMeta p.cl none lw) lw Ir BQ γA γA.ph d.γB d.P (Ir d.γB) (BQ d.γB))
  let Pr := freshRestPr (GF := GF) γr k0 γA.ph.ls lw gr
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  imod dataBorn_finalize_stage_freshWriter gr c img eqD L γd γf γc ρ g 0 γA γA.ph (1 : Qp).half.half (WLb γf)
      d.γB d.P (mvcc.api.mvccW d.gx) Pk Pkh i0 r gic gout γo Hk Pr 1
      $$ HDS Hv Hci Hopen Hpf0 Hnc with ⟨Hv, Hopen, Hnc, #Hlb2⟩
  imodintro
  iframe Hnc
  ihave #HS : finShotB_U γd $$ []
  · iunfold finShotB_U; iexists γf, g; iframe Hbd Hlb2; ipureintro; exact hgn
  ihave #HGall : □ (∀ S, openingGate 2 g.γb γA S) $$ []
  · iapply openingGate_release 2 g.γb γA $$ Hlb2
  ihave #HBG := backend.isBackendSG_isBackendG (openingGate 2 g.γb γA) d.γB d.P _ _ _ _ d.be Pr $$ HBS
  ihave #HB : backend.isBackend d.γB d.P (mvcc.api.mvccW d.gx) Pk d.be Pr $$ []
  · iapply backend.isBackendG_release (openingGate 2 g.γb γA) d.γB d.P _ Pk d.be Pr $$ HBG HGall
  have h' := bootstrappedCluster.Finalize.wp_proofFreshWriterErr Er membership.RaftCluster.wp_IDO
      membership.RaftCluster.wp_SetID schema.wp_NewMembershipBackend membership.RaftCluster.wp_SetBackendFresh
      membership.RaftCluster.wp_Members hVMLC membership.RaftCluster.wp_IsIDRemoved
      wp_bootClusterRows cfg U c' s bc sto bk bw d (mvcc.api.mvccW d.gx) Pk D
      (DFrac.own 1) (DFrac.own 1) DFrac.discard (DFrac.own 1) Pr hhw hmok hinit hid hbe.1 hm hmr hcl
  wp_apply h' $$ [Hc Hs Hw Hcb Hopen Hrb Hwb] as %err ⟨Hc, Hs, -, Hw, Hopen, Hrb, Herr⟩
  · iframe Hc Hs Hw Hcb Hopen Hrb Hwb
    iframe #
    iapply freshRestPr_rbUpdS_memBkts γr k0 γA.ph.ls lw gr (backend.rbData d.P D)
  ihave HbB : freshWalkRows c img eqD p L γd sto.backend' lw γl gr γr γs k0 Ir cfg WLb true
      $$ [Hv Hopen Htmp Hlwh H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H14 H15 Hbp H17
          Hck Hhalf Hphase Hleft Hreserve Hpl Hrb Hrd Hdl Hhv Hsr Hclaim Hok]
  · iunfold freshWalkRows
    isimp only [ite_true, ↓reduceIte]
    iexists γf, g, γo, i0, r, γc, ρ, γA, gBoot, bk, cil, d, D, gic, gout, Hk
    iframe Hbd HDS Hv Hmove Htmp Hlwh Hseal Hbk Hck Hhalf Hphase
    isplitr; · ipureintro; exact hgn
    isplitl [Hopen]
    · iunfold bkCloseBG
      iexists bk', P', W', Pk', Pr', be', t'
      iframe Hbk' HB' HSC' Hopen
      ipureintro; exact Hbe'
    isplitr; · ipureintro; exact hp
    isplitl [H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H14 H15 H17 Hbp]
    · iunfold bootBackendRowsQGTM
      iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H14 H15 H17
      isplitr; · ipureintro; exact hbe
      isplitr; · iExactEq Hci; rfl
      iExactEq Hbp; rfl
    isplitr; · ipureintro; exact hHkRel
    iframe HBS HSC Hleft Hreserve Hpl Hrb Hrd Hdl Hhv Hsr Hclaim Hok Hlb2
  iapply HΦ
  iframe Hc Hs Hw HO HS
  icases Herr with (Herr | ⟨%Herr, Hdone⟩)
  · ileft
    iframe HbB
    iexact Herr
  iright
  isplitr; · ipureintro; exact Herr
  iframe HbB
  iexists d.be
  iframe Hdone
  iunfold finB
  iframe HS
  iexists bk
  iframe Hbk
  ipureintro; exact hbe.1

theorem dataU.Finalize_freshWalk [HasExt reflectExt] (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (lw γl gr : GName) (γs : srvApi.KVSNames) (WLb : GName → Nat → IProp GF)
    [∀ γf j, Timeless (WLb γf j)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    dataU.Finalize.spec (freshWalkData c img eqD p L lw γl gr γs WLb) cfg :=
  dataU.Finalize_freshWalkErr errNe c img eqD p L lw γl gr γs WLb cfg (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; membership.ValidateMaxLearnerConfig.specErr_errNe membership.wp_ValidateMaxLearnerConfig)

end Perennial.EtcdGrove.etcd_dist.Skel
