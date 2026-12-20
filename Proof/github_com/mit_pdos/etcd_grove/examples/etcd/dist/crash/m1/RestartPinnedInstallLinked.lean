/- Retire the initial restart writer and install an ordinary live writer. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartPinnedLinked

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000

noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (atCtxD dataBkPath SDK)

/- The first replacement starts with a restart guard. Its successor uses the
   ordinary live guard. The old guard can be weakened only after retirement. -/
section restartFirstOpen
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

private theorem restartFirst_quarter_add_quarter : Qp.quarter + Qp.quarter = (1 : Qp).half :=
  Subtype.ext (by simp only [Qp.val_add, Qp.val_quarter, Qp.val_half, Qp.val_one]; grind)

set_option maxHeartbeats 3600000 in
theorem bornInstall_open_restartFirst [HasExt idIssueExt]
    (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (L : GooseLocalGS GF)
    (g : DataGB) (γd γf : GName) (WLb : Nat → IProp GF) [∀ k, Timeless (WLb k)]
    (hW : ∀ a b, a ≤ b → (WLb b ⊢ WLb a))
    (hImg : img L = srvImageM (hG := ⟨G, atCtxD L⟩) c.γ)
    (γA : ApplyNames) (πJ : ApplyPhys) (M : IProp GF) (Z : Ino → IProp GF)
    (γo γc ρ0 : GName) (r0 : Option Nat) (i0 : Ino) (u : Nat)
    (γoB : BNames) (P0 : BParams) (W0 Pk0 Pkh0 : IProp GF)
    (Pr0 : GMap GoString BktData → IProp GF) (Hk0 : Data → IProp GF)
    (γo' γc' ρ1 gic' gout' : GName) (j : w64) (Dj : Data) (is J : Ino)
    (hlive : Robust.dbLive Dj) (hu : u < uint.nat j) (hg : gnAtB g γf)
    (P : BParams) (W Pk : BNames → IProp GF) (key : Option GName := none) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩;
    let Out' : Data → IProp GF := pendingOut ρ1 γc';
    let bm := pendingMd c γc' g.γb ρ1 (some (uint.nat j)) γA πJ (1 : Qp).half.half gic' gout' γo';
    let Qu : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF := fun y =>
      iprop(⌜y.1 = none⌝ ∗
        withBornWriteB γf key (ghostVar g.γv (1 : Qp).half (BornPh.running none none (uint.nat j) (γo', y.2, some (uint.nat j), γc') false (some ρ1) key)) ∗
        M ∗
        onFs (iprop(∃ h : NamesH, ⌜h.cur !! go!"db" = some (.file y.2)⌝ ∗
          osNames (L := atCtxD L) J (.only [go!"db"]) (.own Qp.quarter) h)));
    let Qc : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF := fun y =>
      iprop(withBornWriteB γf key (ghostVar g.γv (1 : Qp).half (BornPh.running none none (uint.nat j) (γo', y.2, some (uint.nat j), γc') false (some ρ1) key)) ∗
        Z y.2);
    let E := ((((⊤ : CoPset) ∖ ↑(dbNs (config.backendPathOf c.dd))) ∖ ↑osN) ∖ ↑osShN) ∖ ↑dataBN;
    let finish := iprop(srvRetired ρ0 -∗ restartPendingGuard γA γA.ph (1 : Qp).half.half -∗
      monoNatLbOwn γf (uint.nat j) -∗
      □ (∀ k : w64, ⌜uint.nat k ≤ uint.nat j⌝ -∗ rmTB γf WLb k) ={E}=∗ M);
    let Qr : Fs.Ino → IProp GF := fun _ =>
      iprop(withBornWriteB γf key (ghostVar g.γv (1 : Qp).half (BornPh.running (some j) none u (γo, i0, r0, γc) true (some ρ0) key)) ∗
        bornInstallReceipt c L γd j);
    ⊢ dataStoreB c img eqD L g γd γf WLb (defrag := key) -∗ bootClosed g.γb -∗
      finish -∗ (∀ i : Ino, M -∗ onFs (nameAtFQJ (config.backendPathOf c.dd) srvRowShare i J) -∗ Z i) -∗
      cmtInvLastR γoB P0 W0 Pk0 Pkh0 Pr0 (restartPendingKB c γc g.γb ρ0 r0 γA γA.ph (1 : Qp).half.half) γo Hk0 -∗
      srvLive ρ1 -∗ pendingGuard γA πJ (1 : Qp).half.half -∗
      ghostMapElem g.γT j DFrac.discard Dj -∗ □ img L j Dj -∗
      □ (⌜0 < uint.nat j⌝ → floorNz γf) -∗
      (∃ R : Roots, Robust.dataPin g.γR R ∗ ⌜RootsOk R⌝ ∗ osRoots (L := atCtxD L) R ∗
        osPathS (L := atCtxD L) R (config.snapDirOf c.dd) DFrac.discard J) -∗
      tokQ γo' -∗ monoNatAuthOwn γc' 1 (uint.nat (metaIdx Dj)) -∗
      savedPredOwn gic' DFrac.discard (fun p : Data × Data => kbStageIC c g.γb p.1 p.2) -∗
      savedPredOwn gout' DFrac.discard Out' -∗
      £ 1 -∗ £ 1 -∗
      fileAtID (config.backendPathOf c.dd) srvRowShare is J Qr -∗
      newFileM (config.backendPathOf c.dd) false Dj Qu Qc P W Pk bm := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  intro Out' bm Qu Qc E finish Qr
  iintro #Hs #HclB Hfinish Hpack #Hlast0 Hl1 HG1 #Hlit #Hi #Hfnz
    ⟨%R0, #HpR0, %hok0, #HR0, #Hpath0⟩ Htok' Hcap' #Hgic' #Hgout' Hlc1 Hlc2 Hfid
  ihave #HimgJ : srvImageM c.γ j Dj $$ []
  · rw [← hImg]; iexact Hi
  icases recv_image_lb c.γ j Dj $$ HimgJ with ⟨%Cj, #HclCj, %hCj⟩
  have hj_meta : uint.nat (metaIdx Dj) = uint.nat j := congrArg uint.nat hCj.2
  iunfold dataStoreB at Hs
  icases Hs with ⟨#Hinv, %hsto, #Hhand, -⟩
  obtain ⟨cf, hfs⟩ := hsto.2.1
  haveI : FsNoErrAll := by
    have hS : cf.S = (inferInstance : ExtSemantics fsExt) :=
      cf.has.sem_eq.symm.trans (inferInstance : HasExt fsExt).sem_eq
    have h1 := cf.ne; rw [hS] at h1; exact h1
  have hpath_eq : config.backendPathOf c.dd = child (config.snapDirOf c.dd) go!"db" := rfl
  iunfold fileAtID at Hfid
  isimp only [onFs_eq] at Hfid
  icases Hfid with ⟨Hnf, Hv, #Hrec⟩
  iunfold nameAtFQJD at Hnf
  icases Hnf with ⟨%R1, %d1, %b1, %dq1, %qc1, %h, %hp1, #Hos, #Hsh1, Hps1, Hcp1, Hnm1, #Hdur⟩
  obtain ⟨hp_ch, hnb1, hcur1, hfits1⟩ := hp1
  have hdb_ok : NameOk go!"db" := by unfold NameOk; decide
  obtain ⟨hd1, hb1⟩ := snapCrash.child_inj hdb_ok hnb1 (hpath_eq.symm.trans hp_ch)
  subst d1; subst b1
  have hcp_sp := osCallPerm_split (L := atCtxD L) (callKey R1 (config.snapDirOf c.dd)) qc1.half qc1.half
  rw [Qp.half_add_half] at hcp_sp
  icases hcp_sp.1 $$ Hcp1 with ⟨HcpA, HcpB⟩
  icases osPathS_dfracHalf (L := atCtxD L) R1 (config.snapDirOf c.dd) dq1 J $$ Hps1 with ⟨HpsA, HpsB⟩
  have hnm_sp := osNames_frac (L := atCtxD L) J (.only [go!"db"]) Qp.quarter Qp.quarter h
  rw [restartFirst_quarter_add_quarter] at hnm_sp
  isimp only [srvRowShare] at Hnm1
  icases hnm_sp.1 $$ Hnm1 with ⟨HnqA, HnqB⟩
  iunfold newFileM
  dsimp only [bm, pendingMd]
  isplitr; · ipureintro; rfl
  isplitr [Hgic' Hgout']
  rotate_left
  · iframe Hgic' Hgout'
    ihave #Hlaws := writer_pending_laws c γc' g.γb ρ1 (some (uint.nat j)) (γA.withPh πJ) (1 : Qp).half.half
    iExactEq Hlaws; rfl
  isimp only [onFs_eq]
  iexists J, go!"db", .only [go!"db"], h, some Qp.quarter, Qp.threeQuarters
  isplitr
  · ipureintro
    refine ⟨by simp [NameSet.Mem], Qp.quarter_add_threeQuarters, fun Jx hJx => by simp [hcur1] at hJx⟩
  isplitl [HpsA HcpA]
  · iunfold nameDirF
    iexists R1, config.snapDirOf c.dd, dfracHalf dq1, qc1.half
    iframe Hos Hsh1 HpsA HcpA
    ipureintro; exact ⟨hpath_eq, hdb_ok, hfits1⟩
  isplitl [HnqA]
  · dsimp only [osCrOwn]; iexact HnqA
  -- Continuation `Qu -> Qc` outside `osAUnc`
  isplitr [HpsB HcpB Hpack]
  rotate_left
  · iintro %x %oc %hcr ⟨%hx1, Hv', HM, Hnq2⟩ HcrO
    isimp only [onFs_eq] at Hnq2
    icases Hnq2 with ⟨%h2, %hcur2, Hnq2⟩
    rcases oc with _ | ⟨y, s, i'⟩
    · isimp only [osCrOutO, crOut] at HcrO
      have ex2 : x.2 = is := by
        simp only [crIno, hcur1, Option.some.injEq, Fs.Node.file.injEq] at hcr
        exact hcr.symm
      subst ex2
      ihave %eh := osNames_agree (L := atCtxD L) J (.only [go!"db"]) _ _ h h2 $$ HcrO Hnq2
      subst h2
      ihave Hnm_full : osNames (L := atCtxD L) J (.only [go!"db"]) (DFrac.own srvRowShare) h $$ [HcrO Hnq2]
      · isimp only [srvRowShare]; iapply hnm_sp.2; iframe HcrO Hnq2
      dsimp only [Qc]
      iframe Hv'
      iapply Hpack $$ %x.2 HM
      isimp only [onFs_eq]
      iunfold nameAtFQJ
      iexists R1, config.snapDirOf c.dd, go!"db", dfracHalf dq1, qc1.half, h
      iframe Hos Hsh1 HpsB HcpB Hnm_full
      ipureintro; exact ⟨hpath_eq, hdb_ok, hcur1, hfits1⟩
    · isimp only [osCrOutO, crOut] at HcrO
      icases HcrO with ⟨%hnone, -, -⟩
      exfalso
      have h1 := hnone.1
      rw [hcur1] at h1
      cases h1
  -- Atomic update `osAUnc`
  iapply osAUnc_coiter (L := atCtxD L) _ _ _ iprop(
    osNames (L := atCtxD L) J (.only [go!"db"]) (.own Qp.quarter) h ∗
    withBornWriteB γf key (ghostVar g.γv (1 : Qp).half (BornPh.running (some j) none u (γo, i0, r0, γc) true (some ρ0) key)) ∗
    finish ∗ srvLive ρ1 ∗ pendingGuard γA πJ (1 : Qp).half.half ∗
    tokQ γo' ∗ monoNatAuthOwn γc' 1 (uint.nat (metaIdx Dj)) ∗ £ 1 ∗ £ 1) _
    $$ [] [HnqB Hv Hfinish Hl1 HG1 Htok' Hcap' Hlc1 Hlc2]
  rotate_left
  · iframe HnqB Hv Hfinish Hl1 HG1 Htok' Hcap' Hlc1 Hlc2
  iintro !> ⟨HnqB, Hv, Hfinish, Hl1, HG1, Htok', Hcap', Hlc1, Hlc2⟩
  unfold osAUncPre
  iintro Hnc
  imod inv_acc (dataBN_sub_openMaskB (config.backendPathOf c.dd)) $$ Hinv with ⟨Hi', Hclose⟩
  imod Hi' with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  icases (withBornWriteB_sep γf key _).1 $$ Hv with ⟨Hv, Hfree⟩
  imod dataRepB_write c eqD L g γf WLb (some j) none u (γo, i0, r0, γc) true (some ρ0) γd key
    $$ [$Hv $Hfree $Hrep] with ⟨Hv, Hrep, Hrestore⟩
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hd, #Hl1d, #Hl2d, Hpv, Hrow, %n, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
  subst hph
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.inst] at Htr
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB] at Hb
  icases Hb with ⟨%hpr, ⟨%R2, %jd, %jm, %js2, %i02, %hd2, %hm2, %hs2, %γt2, %γk, %γl, %γh, %γc2, %nl2,
    %hf2, #HpR2, #Hcpy, #H1, #H2, #H3, Hcd, Htd, Hcm, Hmr, Hsc, Hdbn, #Hnl2, Hpk, #Hps, Htok0, Htk,
    Hc1, Hc2, Hc3, Hlend, Hfr, Hroot, Hpv2⟩, #Hsn, #Hfl0⟩
  obtain ⟨hrd2, hown2, hcl2, hcur2, hrtup2, hne1⟩ := hf2
  obtain ⟨eγt, er0, eγc⟩ : γo = γt2 ∧ r0 = d.prov ∧ γc = γc2 := by
    simpa only [Prod.mk.injEq, runOpenedB, true_and] using hrtup2
  subst eγt; subst er0; subst eγc
  ihave %eR2 := dataPin_agreeB g.γR R2 R0 $$ HpR2 HpR0
  subst R2
  ihave %hJ_eq : ⌜J = js2 ∧ J = J⌝ $$ []
  · iapply bornInstall_directory c L R0 jd js2 J J hok0 hrd2
    iframe HR0 Hpath0 H3
  have eJ : J = js2 := hJ_eq.1
  subst js2
  -- Extract `Hl0 : srvLive ρ0` from `runPinB ... (some ρ0)`
  isimp only [runFileB] at Hpk
  icases Hpk with ⟨Hl0, Hslot0⟩
  isimp only [runTokenB] at Htok0
  imod bornInstall_openCommit c L g γd γf γc ρ0 ρ1 γc' WLb hW R0 j J i02 is hs2 h d Dj
      hlive hpr.2.1 hpr.2.2.2 hcur1 γoB P0 W0 Pk0 Pkh0 Pr0 γo Hk0
      (restartPendingGuard γA γA.ph (1 : Qp).half.half) (pendingGuard γA πJ (1 : Qp).half.half)
      u hu (config.backendPathOf c.dd)
      $$ Hrec HimgJ Hlit Hdur [] HclB Hfnz [Hd Hpv Hpv2 Hdbn HnqB Htok0 Hl0 Hfr Hl1 Hcap' HG1 Htr Hrow] Hnc
      with ⟨Hnames, Hfile, HK1, Hnc, Hcommit⟩
  · iExactEq Hlast0; rfl
  · dsimp only
    iframe Hd Hpv Hpv2 Hdbn HnqB Htok0 Hl0 Hfr Hl1 Hcap' HG1 Htr Hrow
  imodintro
  isimp only at Hnames
  iframe Hnames Hfile Hnc
  isplitl [HK1]
  · iExactEq HK1; rfl
  isplit
  · iintro ⟨Hnames, Hfile, HK1⟩
    icases Hcommit with ⟨Hab, -⟩
    imod Hab $$ Hnames Hfile [HK1] with
      ⟨⟨Hd, Hpv, Hpv2⟩, Hdbn, HnqB, Htok0, ⟨Hl0, Hfr, Hl1, Hcap', HG1⟩, Htr, Hrow⟩
    · iExactEq HK1; rfl
    ihave Hplain : dataRepB c eqD L g γd γf WLb (live := false) $$ [Hd Hpv Hrow Hn Hpf Hv' Htr Hcd Htd Hcm Hmr Hsc Hdbn Hl0 Hslot0 Htok0 Htk
        Hc1 Hc2 Hc3 Hlend Hfr Hroot Hpv2]
    · iunfold dataRepB
      iexists d
      iframe Hd Hl1d Hl2d Hpv Hrow
      iexists n
      iframe Hn Hpf
      iexists (BornPh.running (some j) none u (γo, i0, d.prov, γc) true (some ρ0))
      iframe Hv'
      isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.inst, dataBodyB]
      iframe Htr Hsn Hfl0
      isplitr; · ipureintro; exact hpr
      iexists R0, jd, jm, J, i02, hd2, hm2, hs2, γo, γk, γl, γh, γc, nl2
      isimp only [runTokenB]
      iframe HpR2 Hcpy H1 H2 H3 Hcd Htd Hcm Hmr Hsc Hdbn Hnl2 Hps Htok0 Htk Hc1 Hc2 Hc3 Hlend Hfr Hroot Hpv2
      isplitr; · ipureintro; exact ⟨hrd2, hown2, hcl2, hcur2, rfl, hne1⟩
      isimp only [runFileB]; iframe Hl0 Hslot0
    imod Hrestore $$ %(some j) %none %u %(γo, i0, d.prov, γc) %true %(some ρ0) Hv Hplain with ⟨Hv, Hfree, Hrep⟩
    imod Hclose $$ [Hrep] with -
    · inext; ileft; iExactEq Hrep; rfl
    ihave Hv := (withBornWriteB_sep γf key _).2 $$ [$Hv $Hfree]
    imodintro
    isimp only at HnqB
    isplitl [HnqB]; · iExactEq HnqB; rfl
    iframe Hv Hfinish Hl1 HG1 Htok' Hcap' Hlc1 Hlc2
  · iintro %y ⟨%hcr, #Hrec1, Hout⟩
    icases Hcommit with ⟨-, Hco⟩
    imod Hco $$ %y.1 %y.2 %hcr Hout with
      ⟨⟨%hy1, %hy2⟩, ⟨Hd, Hpv, Hpv2⟩, Hhalf, Hq, -, #Hret, HG0, Hl1, Hfr', Htr', Hrow', #Hlp', #Hfl1, #Hrm⟩
    have ey2 : y.2 = is := hy2
    subst ey2
    isimp only at Hhalf Hq
    imod Hfinish $$ Hret HG0 Hfl1 Hrm with HM
    imod bornOpen_livePin c img L g γf WLb y.2 (some (uint.nat j)) Dj γo' γc' ρ1
        (pendingGuard γA πJ (1 : Qp).half.half) (kbStageIC c g.γb) Out' gic' gout'
        (config.backendPathOf c.dd) P W Pk $$ Hhand Hlc1 Hlc2 Hl1 [] with Hpin'
    · iExactEq Hrec1; rfl
    icases runFileB_init g γo' y.2 (some (uint.nat j)) γc' ρ1 $$ [$Hpin' $Htok'] with ⟨Hpin', Htok'⟩
    imod ghostVar_update_halves
        (BornPh.running none none (uint.nat j) (γo', y.2, some (uint.nat j), γc') false (some ρ1)) g.γv _ _
      $$ Hv Hv' with ⟨Hv, Hv'⟩
    iunfold nameCrash at Hdur
    icases Hdur with ⟨%nl1, #Hcl1, %hcl1⟩
    ihave Hplain : dataRepB c eqD L g γd γf WLb (live := false) $$ [Hd Hpv Hrow' Hn Hpf Hv' Htr' Hcd Htd Hcm Hmr Hsc Hhalf Hpin' Htok' Htk
        Hc1 Hc2 Hc3 Hfr' Hroot Hpv2]
    · iunfold dataRepB
      iexists (daRenDone (uint.nat j) Dj d)
      iframe Hd Hpv Hrow'
      isplitr; · simp only [daRenDone, optLb]; ipureintro; trivial
      isplitr
      · simp only [daRenDone]
        iapply optLb_orInl WLb iprop(False) (some (uint.nat j)) $$ Hlp'
      iexists n
      iframe Hn Hpf
      iexists (BornPh.running none none (uint.nat j) (γo', y.2, some (uint.nat j), γc') false (some ρ1))
      iframe Hv'
      isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.inst, dataBodyB]
      iframe Htr'
      isplitr; · ipureintro; exact ⟨rfl, rfl, (fun _ h => by cases h), rfl⟩
      isplitl [Hcd Htd Hcm Hmr Hsc Hhalf Hpin' Htok' Htk Hc1 Hc2 Hc3 Hfr' Hroot Hpv2]
      · iexists R0, jd, jm, J, y.2, hd2, hm2, h, γo', γk, γl, γh, γc', nl1
        isimp only [daRenDone, runDbB, runLendB, lendBB]
        iframe HpR2 Hcpy H1 H2 H3 Hcd Htd Hcm Hmr Hsc Hhalf Hpin' Hps Htok' Htk Hc1 Hc2 Hc3 Hfr' Hroot Hpv2
        isplitr; · ipureintro; exact ⟨hrd2, hown2, hcl1, hcur1, rfl, hne1⟩
        iunfold commitLbOr; iright; iexact Hcl1
      isplitr
      · simp only [daRenDone]
        cases hj' : d.snaps !! uint.nat j with
        | none =>
          have he : GMap.delete (uint.nat j) d.snaps = d.snaps := by
            apply GMap.ext_iff'.2
            intro t
            by_cases ht : t = uint.nat j
            · subst t; rw [GMap.lookup_delete, hj']
            · rw [GMap.lookup_delete_ne _ (Ne.symm ht)]
          rw [he]; iexact Hsn
        | some Dold =>
          icases (BigSepM.bigSepM_delete (Φ := fun t D => iprop(∃ (k : w64) (V : backend.Data),
            ⌜uint.nat k = t ∧ ∀ D0, eqD D0 V → eqD D0 D⌝ ∗ snapSaved c.γsd k ∗ imgPinB g k V)) hj').1 $$ Hsn with ⟨-, Hrest⟩
          iexact Hrest
      · iintro !> %D1 %hD1
        simp only [daRenDone] at hD1
        cases hD1
        rw [hj_meta]; iexact Hfl1
    imod Hrestore $$ %none %none %(uint.nat j) %(γo', y.2, some (uint.nat j), γc') %false %(some ρ1) Hv Hplain with ⟨Hv, Hfree, Hrep⟩
    imod Hclose $$ [Hrep] with -
    · inext; ileft; iExactEq Hrep; rfl
    ihave Hv := (withBornWriteB_sep γf key _).2 $$ [$Hv $Hfree]
    imodintro
    dsimp only [Qu]
    iframe Hv HM
    isplitr; · ipureintro; exact hy1
    isimp only [onFs_eq]
    iexists h
    iframe Hq
    ipureintro; exact hcur1

end restartFirstOpen
section restartFirstInstall
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-S, I-L. The same outgoing writer stays pinned from take through rename.
The phase changes to logged on success. Retirement waits for directory sync. -/
abbrev restartFirstTakenAt (logged : Bool) (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (L : GooseLocalGS GF) (γd γf : GName) (WLb : Nat → IProp GF)
    (i J : Ino) (j : w64) (D : Data) (ρ : GName) (γ : ApplyNames) (key : Option GName := none) : IProp GF :=
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  bornTakenAt logged c img eqD L γd γf WLb i J j D (some ρ)
    (fun γb r γB => selectedRestartWriterB c γb r γB ρ γ) key
/-- I-S, I-F. The in-flight ticket determines the retirement name before
the rename. The logged ticket at that same name is available on success. -/
theorem restartFirst_renStep [HasExt idIssueExt]
    (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (WLb : GooseLocalGS GF → GName → Nat → IProp GF)
    (L : GooseLocalGS GF) (γd γf : GName) [∀ j, Timeless (WLb L γf j)]
    (ρ : GName) (γ : ApplyNames) (j : w64) (J old : Ino) (D : Data)
    (γo : VDB) (F : Ino → IProp GF) (dsn : GoString)
    (hdst : config.backendPathOf c.dd = child dsn go!"db") (hlive : Robust.dbLive D)
    (hImg : letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩; img L = srvImageM c.γ) (key : Option GName := none) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
    withBornWriteB γf key (restartFirstTakenAt false c img eqD L γd γf (WLb L γf) old J j D ρ γ key) ∗
      (∃ m : Membership, confAt c.γ.cl (uint.nat j) m ∗ confRowW c.γ.cl j D m) ∗ □ WLb L γf (uint.nat j) ⊢
      ∃ g : DataGB, ⌜gnAtB g γf⌝ ∗ dataStoreB c img eqD L g γd γf (WLb L γf) (defrag := key) ∗
        bornMember c L γd ∗ renStep (snap.snapDBPath (config.snapDirOf c.dd) j) (config.backendPathOf c.dd)
        γo (some (1 : Qp).half) (some srvRowShare) J F
        (fun i => iprop(withBornWriteB γf key (restartFirstTakenAt true c img eqD L γd γf (WLb L γf) old J j D ρ γ key) ∗
          bornInstallReceipt c L γd j ∗ F i)) := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  iintro ⟨Htk, Hconf, Hwl⟩
  icases (withBornWriteB_sep γf key _).1 $$ Htk with ⟨Htk, Hfree⟩
  isimp only [restartFirstTakenAt, bornTakenAt] at Htk
  icases Htk with ⟨%g, %a, %r, %γB, %hx, #Hs, Hv, #Hm, Hrest⟩
  iexists g
  iframe Hs Hm
  isplitr; · ipureintro; exact hx.1
  iapply bornInstall_renStepAt c img eqD L γd γf (WLb L γf) j J old D γo F dsn hdst hlive (some ρ)
    (fun γb r γB => selectedRestartWriterB c γb r γB ρ γ) key hImg $$ [Hv Hrest Hfree $Hconf $Hwl]
  iapply (withBornWriteB_sep γf key _).2
  iframe Hfree
  iunfold bornTakenAt
  iexists g, a, r, γB
  iframe Hs Hv Hm Hrest
  ipureintro; exact hx

/-- I-S, I-B, I-L. The live file update starts with the logged rename.
Its commit transfers the outgoing guard to the new open receipt. No
apply-thread share is borrowed while the file operation can still retry. -/
theorem restartFirst_open [HasExt idIssueExt]
    (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (L : GooseLocalGS GF) (γd γf : GName)
    (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)] (hW : ∀ a b, a ≤ b → (WLb b ⊢ WLb a))
    (g : DataGB) (hg : gnAtB g γf) (γ : ApplyNames) (π : ApplyPhys)
    (old J : Ino) (j : w64) (D : Data) (hlive : Robust.dbLive D)
    (hImg : img L = srvImageM (hG := ⟨G, atCtxD L⟩) c.γ)
    (ρ0 γt γc ρ gic gout : GName) (F : Ino → IProp GF) (is : Ino)
    (P : BParams) (W Pk : BNames → IProp GF) (key : Option GName := none) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩;
    let path := config.backendPathOf c.dd;
    let u := uint.nat j;
    let md := pendingMd c γc g.γb ρ (some u) γ π (1 : Qp).half.half gic gout γt;
    let M := iprop(srvRetired ρ0 ∗ pendingGuard γ γ.ph (1 : Qp).half.half ∗
      □ (∀ k : w64, ⌜uint.nat k ≤ u⌝ -∗ rmTB γf WLb k));
    let Z := fun i => iprop(srvRetired ρ0 ∗ pendingGuard γ γ.ph (1 : Qp).half.half ∗
      onFs (nameAtFQJ path srvRowShare i J) ∗ □ (∀ k : w64, ⌜uint.nat k ≤ u⌝ -∗ rmTB γf WLb k));
    let Qr := fun i => iprop(withBornWriteB γf key (restartFirstTakenAt true c img eqD L γd γf WLb old J j D ρ0 γ key) ∗
      bornInstallReceipt c L γd j ∗ F i);
    let Qu := selectedOpenQu L g γf WLb γt γc ρ ρ0 γ J u key;
    let Qo := selectedOpenQo L g γf WLb γt γc ρ ρ0 γ J u path key;
    ⊢ dataStoreB c img eqD L g γd γf WLb (defrag := key) -∗ bootClosed g.γb -∗ floorNz γf -∗
      srvLive ρ -∗ dghostVar π.wr (DFrac.own 1) false -∗ tokQ γt -∗
      monoNatAuthOwn γc 1 (uint.nat (metaIdx D)) -∗
      savedPredOwn gic DFrac.discard (fun p : Data × Data => kbStageIC c g.γb p.1 p.2) -∗
      savedPredOwn gout DFrac.discard (pendingOut ρ γc) -∗
      fileAtID path srvRowShare is J Qr -∗ £ 3 -∗ newFileM path false D Qu Qo P W Pk md := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  intro path u md M Z Qr Qu Qo
  iintro #Hs #Hcl #Hnz Hl Hwr Ht Hcap #Hic #Hout Hfile Hlc
  ihave #Hstore := Hs
  iunfold dataStoreB at Hs
  icases Hs with ⟨-, %hsto, -⟩
  obtain ⟨cf, hfs⟩ := hsto.2.1
  haveI : FsNoErrAll := by
    have hS : cf.S = (inferInstance : ExtSemantics fsExt) :=
      cf.has.sem_eq.symm.trans (inferInstance : HasExt fsExt).sem_eq
    have h1 := cf.ne; rw [hS] at h1; exact h1
  iunfold fileAtID at Hfile
  isimp only [onFs_eq, Qr, restartFirstTakenAt, bornTakenAt] at Hfile
  icases Hfile with ⟨Hname, Htk, #Hrec, -⟩
  icases (withBornWriteB_sep γf key _).1 $$ Htk with ⟨Htk, Hfree⟩
  icases Htk with ⟨%g0, %a, %r, %γB, %hx, -, Hv, -, #Hwriter, -, #Hlit, #Himg, -, Hroots⟩
  have eg := gnAtB_agree hx.1 hg
  subst g0
  obtain ⟨γo, i0, r0, γc0⟩ := r
  have ei : i0 = old := hx.2.1
  subst i0
  iunfold selectedRestartWriterB at Hwriter
  icases Hwriter with ⟨%P0, %W0, %Pk0, %Pkh0, %Pr0, %IC, %Hk0, %gic0, %gout0, #Hcmt⟩
  iunfold cmtInvKcH at Hcmt
  icases Hcmt with ⟨-, -, -, -, -, -, #Hlast⟩
  icases (lc_split (n := 1) (m := 2)).1 $$ Hlc with ⟨-, Hlc⟩
  icases (lc_split (n := 1) (m := 1)).1 $$ Hlc with ⟨H1, H2⟩
  ihave Hlive := bornInstall_open_restartFirst c img eqD L g γd γf WLb hW hImg γ π M Z γo γc0 ρ0 r0 old a
    γB P0 W0 Pk0 Pkh0 Pr0 Hk0 γt γc ρ gic gout j D is J hlive hx.2.2 hg P W Pk key
    $$ Hstore Hcl [] [] Hlast Hl [Hwr] Hlit Himg [] Hroots Ht Hcap Hic Hout H1 H2 [Hname Hv Hfree]
  · iintro #Hret HG - #Hrm
    ihave HG' := restartPendingGuard_to_pendingGuard γ γ.ph (1 : Qp).half.half $$ HG
    imodintro
    dsimp only [M]; iframe Hret HG' Hrm
  · iintro %i ⟨#Hret, HG, #Hrm⟩ Hpath; dsimp only [Z]; iframe Hret HG Hpath Hrm
  · iunfold pendingGuard; ileft; iexact Hwr
  · iintro !> -; iexact Hnz
  · iunfold fileAtID
    isimp only [onFs_eq]
    iframe Hname Hrec
    iapply (withBornWriteB_sep γf key _).2
    iframe Hv Hfree
  iExactEq Hlive; rfl

/-- I-S, I-B, I-L. Carry a taken ticket through the live install. Choose
the replacement names once, before the rename. The same file predicates
connect the rename to newFileM and its result to the SetBackend update.
The backend lock and hook predicates remain parameters of the caller. -/
theorem restartFirst_install [HasExt idIssueExt]
    (c : DataNU) (img : GooseLocalGS GF → w64 → Data → IProp GF)
    (eqD : Data → Data → Prop) (WLb : GooseLocalGS GF → GName → Nat → IProp GF)
    (L : GooseLocalGS GF) (γd γf : GName) [∀ j, Timeless (WLb L γf j)]
    (hW : ∀ a b, a ≤ b → (WLb L γf b ⊢ WLb L γf a))
    (ρ0 : GName) (g : DataGB) (hg : gnAtB g γf)
    (γ : ApplyNames) (π : ApplyPhys) (j : w64) (J old : Ino) (D : Data)
    (γo : VDB) (F : Ino → IProp GF) (hlive : Robust.dbLive D)
    (hImg : img L = srvImageM (hG := ⟨G, atCtxD L⟩) c.γ) (key : Option GName := none) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩;
    let path := config.backendPathOf c.dd;
    let E := ((⊤ ∖ ↑ciN) ∖ ↑dataBN) ∖ ↑cmtN;
    ⊢ bootClosed g.γb -∗ floorNz γf -∗ dghostVar π.wr (DFrac.own 1) false -∗
      □ WLb L γf (uint.nat j) -∗
      (∃ m : Membership, confAt c.γ.cl (uint.nat j) m ∗ confRowW c.γ.cl j D m) -∗
      withBornWriteB γf key (restartFirstTakenAt false c img eqD L γd γf (WLb L γf) old J j D ρ0 γ key) -∗
      |==> ∃ (γt γc ρ gic gout : GName) (Qr : Ino → IProp GF)
               (Qu Qo : Option (Nat × Nat × Ino) × Ino → IProp GF),
        ⌜∀ y, (Qo y ⊢ srvRetired ρ0)⌝ ∗
        renStep (snap.snapDBPath (config.snapDirOf c.dd) j) path γo
          (some (1 : Qp).half) (some srvRowShare) J F Qr ∗
        (∀ is : Ino, fileAtID path srvRowShare is J Qr -∗ £ 3 -∗
          ∀ (P : BParams) (W Pk : BNames → IProp GF),
          newFileM path false D Qu Qo P W Pk
            (pendingMd c γc g.γb ρ (some (uint.nat j)) γ π (1 : Qp).half.half gic gout γt)) ∗
        (∀ (i : Ino) (γB : BNames) (P : BParams) (W Pk Pkh : BNames → IProp GF)
            (Pr : BNames → GMap GoString BktData → IProp GF) (Hk : BNames → Data → IProp GF)
            (ψ : ApplyPhys) (Lk : TLink GF) (s : ApplyState),
          applyRegd γ -∗ inv applyN (consInv (γ.withPh ψ) TRow.triv Lk) -∗
          openOutMH path γB P W Pk Pkh false Qo i
            (pendingMd c γc g.γb ρ (some (uint.nat j)) γ π (1 : Qp).half.half gic gout γt) Pr Hk -∗
          applyThreadQ (γ.withPh ψ) (1 : Qp).half.half s -∗
          |NC={⊤ ∖ ↑ciN, E}=> srvRetired ρ0 ∗ applyThread (γ.withPh ψ) s ∗ dghostVar π.wr (DFrac.own 1) false ∗
            (ghostVar γ.cur (1 : Qp).half.half (futPhys π γB) ={E, ⊤ ∖ ↑ciN}=∗
              withBornWriteB γf key (selectedActiveAt c img eqD L γd γf (WLb L γf) γB i j (γ.withPh (futPhys π γB)) ρ key) ∗
              onFs (nameAtFQJ path srvRowShare i J) ∗ backend.inoCur γB.db (1 : Qp).half.half i ∗
              □ (∀ k : w64, ⌜uint.nat k ≤ uint.nat j⌝ -∗ rmTB γf (WLb L γf) k))) := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  intro path E
  iintro #Hcl #Hnz Hwr #Hwl Hconf Htk
  icases restartFirst_renStep c img eqD WLb L γd γf ρ0 γ j J old D γo F
    (config.snapDirOf c.dd) rfl hlive hImg key $$ [$Htk $Hconf $Hwl] with ⟨%g0, %hg0, #Hs, #Hmem, Hren⟩
  have eg := gnAtB_agree hg0 hg
  subst g0
  imod dghostVar_alloc (GF := GF) false with ⟨%ρ, Hl⟩
  imod tokQ_alloc_cell L with ⟨%γt, Ht, Hbind⟩
  imod mono_nat_own_alloc (GF := GF) (uint.nat (metaIdx D)) with ⟨%γc, Hcap, -⟩
  imod saved_pred_alloc (GF := GF) (fun x : Data × Data => kbStageIC c g.γb x.1 x.2)
    DFrac.discard DFrac.valid_discard with ⟨%gic, #Hic⟩
  imod saved_pred_alloc (GF := GF) (pendingOut ρ γc) DFrac.discard DFrac.valid_discard with ⟨%gout, #Hout⟩
  let u := uint.nat j
  let Qr := fun i => iprop(withBornWriteB γf key (restartFirstTakenAt true c img eqD L γd γf (WLb L γf) old J j D ρ0 γ key) ∗
      bornInstallReceipt c L γd j ∗ F i)
  let Qu := selectedOpenQu L g γf (WLb L γf) γt γc ρ ρ0 γ J u key
  let Qo := selectedOpenQo L g γf (WLb L γf) γt γc ρ ρ0 γ J u path key
  imodintro
  iexists γt, γc, ρ, gic, gout, Qr, Qu, Qo
  isplitr
  · ipureintro
    exact selectedOpenQo_retired L g γf (WLb L γf) γt γc ρ ρ0 γ J u path key
  isplitl [Hren]; · iExactEq Hren; rfl
  isplitl [Hl Hwr Ht Hcap]
  · iintro %is Hfile Hlc %P %W %Pk
    iapply restartFirst_open c img eqD L γd γf (WLb L γf) hW g hg γ π old J j D hlive hImg
      ρ0 γt γc ρ gic gout F is P W Pk key $$ Hs Hcl Hnz [Hl] Hwr Ht Hcap Hic Hout Hfile Hlc
    iunfold srvLive; iexact Hl
  iintro %i %γB %P %W %Pk %Pkh %Pr %Hk %ψ %Lk %s Hreg Hi Hopen Hst
  ihave Hres := selectedStore_swap c img eqD L γd γf (WLb L γf) g hg j J γt γc ρ ρ0 gic gout γ π
    ψ Lk s i γB P W Pk Pkh Pr Hk key $$ Hs Hmem Hbind Hreg Hi Hopen Hst
  iExactEq Hres; rfl

end restartFirstInstall
end Perennial.EtcdGrove.etcd_dist.Skel

namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
  go_etcd_io.etcd.server.v3.etcdserver.cindex etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage)
open Perennial.EtcdGrove.Skel.Model (MOk WOk recover)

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
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04
variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
open WalKeepR
attribute [local instance] Perennial.EtcdGrove.Skel.Model.walAbs_countable

open Iris.Std Fs backend storage


/-- A successful first replacement returns the ordinary live writer
    at the physical names selected by SetBackend. -/
theorem memberRestartFirst_install (L : GooseLocalGS etcdDistGF) (γd γf : GName)
    (ic : Cluster → Prop) (ρ0 : GName)
    (γ : ApplyNames) (π : ApplyPhys) (j : w64) (J old : Ino) (D : Data)
    (γo : VDB) (F : Ino → IProp etcdDistGF) (hlive : Robust.dbLive D)
    (key : Option GName := none) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let C := memberDataNU c d bl i
    let T := fun δ ρ => memberSelectedStoreAt c d bl i L γd γf δ ic ρ key
    let Wlb := seamLbStar c d i L γf
    let path := config.backendPathOf C.dd;
    let E := ((⊤ ∖ ↑ciN) ∖ ↑dataBN) ∖ ↑cmtN;
    ⊢ dghostVar π.wr (DFrac.own 1) false -∗
      □ Wlb (uint.nat j) -∗ □ floorNz γf -∗
      (∃ m : Membership, confAt C.γ.cl (uint.nat j) m ∗ confRowW C.γ.cl j D m) -∗
      withBornWriteB γf key ((memberRestartStore c d bl i L γd γf γ ρ0 ic key).Tkn old J j D) -∗
      |==> ∃ (g : DataGB) (γt γc ρ gic gout : GName) (Qr : Ino → IProp etcdDistGF)
               (Qu Qo : Option (Nat × Nat × Ino) × Ino → IProp etcdDistGF),
        ⌜gnAtB g γf⌝ ∗ bootClosed g.γb ∗
        ⌜∀ y, (Qo y ⊢ srvRetired ρ0)⌝ ∗
        renStep (snap.snapDBPath (config.snapDirOf C.dd) j) path γo
          (some (1 : Qp).half) (some srvRowShare) J F Qr ∗
        (∀ is : Ino, fileAtID path srvRowShare is J Qr -∗ £ 3 -∗
          ∀ (P : BParams) (W Pk : BNames → IProp etcdDistGF),
          newFileM path false D Qu Qo P W Pk
            (pendingMd C γc g.γb ρ (some (uint.nat j)) γ π (1 : Qp).half.half gic gout γt)) ∗
        (∀ (i : Ino) (γB : BNames) (P : BParams) (W Pk Pkh : BNames → IProp etcdDistGF)
            (Pr : BNames → GMap GoString BktData → IProp etcdDistGF) (Hk : BNames → Data → IProp etcdDistGF)
            (ψ : ApplyPhys) (Lk : TLink etcdDistGF) (s : ApplyState),
          applyRegd γ -∗ inv applyN (consInv (γ.withPh ψ) TRow.triv Lk) -∗
          openOutMH path γB P W Pk Pkh false Qo i
            (pendingMd C γc g.γb ρ (some (uint.nat j)) γ π (1 : Qp).half.half gic gout γt) Pr Hk -∗
          applyThreadQ (γ.withPh ψ) (1 : Qp).half.half s -∗
          |NC={⊤ ∖ ↑ciN, E}=> srvRetired ρ0 ∗ applyThread (γ.withPh ψ) s ∗ dghostVar π.wr (DFrac.own 1) false ∗
            (ghostVar γ.cur (1 : Qp).half.half (futPhys π γB) ={E, ⊤ ∖ ↑ciN}=∗
              withBornWriteB γf key ((T (γ.withPh (futPhys π γB)) ρ).Tk γB i J j) ∗
              onFs (nameAtFQJ path srvRowShare i J) ∗ backend.inoCur γB.db (1 : Qp).half.half i ∗
              □ (∀ k : w64, ⌜uint.nat k ≤ uint.nat j⌝ -∗ rmTB γf Wlb k))) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro C T Wlb path E
  dsimp only [T, memberSelectedStoreAt, memberRestartStore, bornSrvStore]
  iintro Hwr Hwl #Hnz Hconf Htk
  icases (withBornWriteB_sep γf key _).1 $$ Htk with ⟨⟨Htk, #Hrd, %g, %hg, #Hcl⟩, Hfree⟩
  ihave Htk := (withBornWriteB_sep γf key _).2 $$ [$Htk $Hfree]
  have h := restartFirst_install C (image c d bl) sameImage (seamLbStar c d i) L γd γf
    (fun a b hab => walLbN_mono (memberNr c d i L) L γf a b hab)
    ρ0 g hg γ π j J old D γo F hlive rfl key
  simp only [restartFirstTakenAt] at h
  imod h $$ Hcl Hnz Hwr Hwl Hconf Htk with
    ⟨%γt, %γc, %ρ, %gic, %gout, %Qr, %Qu, %Qo, %hRet, Hren, Hnew, Hout⟩
  imodintro
  iexists g, γt, γc, ρ, gic, gout, Qr, Qu, Qo
  iframe Hcl Hren Hnew
  isplitr
  · ipureintro; exact hg
  isplitr; · ipureintro; exact hRet
  iintro %k %γB %P %W %Pk %Pkh %Pr %Hk %ψ %Lk %st Hreg Hinv Hoo Hst Hnc
  imod Hout $$ %k %γB %P %W %Pk %Pkh %Pr %Hk %ψ %Lk %st Hreg Hinv Hoo Hst Hnc with
    ⟨Hnc, #Hret, Hst, Hwr, Hclose⟩
  imodintro
  iframe Hnc Hret Hst Hwr
  iintro Hcur
  imod Hclose $$ Hcur with ⟨Hact, Hname, Hino, Hrm⟩
  imodintro
  iframe Hname Hino Hrm
  icases (withBornWriteB_sep γf key _).1 $$ Hact with ⟨Hact, Hfree⟩
  iapply (withBornWriteB_sep γf key _).2
  iframe Hfree Hact
  isplitr; · iexact Hrd
  iexists g
  iframe Hcl
  ipureintro
  exact hg

/-- The old pin comes out before rename. Both cases use the new pin and
    registration to return a live ticket of this same store. -/
theorem memberRestartPinned_install (L : GooseLocalGS etcdDistGF) (γd γf : GName)
    (ρw : GName) (ic : Cluster → Prop) (p : GName)
    (γ : ApplyNames) (π : ApplyPhys) (j : w64) (J old : Ino) (D : Data)
    (γo : VDB) (F : Ino → IProp etcdDistGF) (hlive : Robust.dbLive D)
    (key : Option GName := none) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let C := memberDataNU c d bl i
    let T := memberRestartPinnedStore c d bl i L γd γf γ ρw ic p key
    let Wlb := seamLbStar c d i L γf
    let path := config.backendPathOf C.dd;
    let E := ((⊤ ∖ ↑ciN) ∖ ↑dataBN) ∖ ↑cmtN;
    ⊢ dghostVar π.wr (DFrac.own 1) false -∗
      □ Wlb (uint.nat j) -∗ □ floorNz γf -∗
      (∃ m : Membership, confAt C.γ.cl (uint.nat j) m ∗ confRowW C.γ.cl j D m) -∗
      withBornWriteB γf key (T.Tkn old J j D) -∗
      |==> ∃ (g : DataGB) (ρ0 γt γc ρ gic gout : GName) (Qr : Ino → IProp etcdDistGF)
               (Qu Qo : Option (Nat × Nat × Ino) × Ino → IProp etcdDistGF),
        ⌜gnAtB g γf⌝ ∗ bootClosed g.γb ∗
        ghostVar p (1 : Qp).half ρ0 ∗ ⌜∀ y, (Qo y ⊢ srvRetired ρ0)⌝ ∗
        renStep (snap.snapDBPath (config.snapDirOf C.dd) j) path γo
          (some (1 : Qp).half) (some srvRowShare) J F Qr ∗
        (∀ is : Ino, fileAtID path srvRowShare is J Qr -∗ £ 3 -∗
          ∀ (P : BParams) (W Pk : BNames → IProp etcdDistGF),
          newFileM path false D Qu Qo P W Pk
            (pendingMd C γc g.γb ρ (some (uint.nat j)) γ π (1 : Qp).half.half gic gout γt)) ∗
        (∀ (i : Ino) (γB : BNames) (P : BParams) (W Pk Pkh : BNames → IProp etcdDistGF)
            (Pr : BNames → GMap GoString BktData → IProp etcdDistGF) (Hk : BNames → Data → IProp etcdDistGF)
            (ψ : ApplyPhys) (Lk : TLink etcdDistGF) (s : ApplyState),
          inv applyN (consInv (γ.withPh ψ) TRow.triv Lk) -∗
          openOutMH path γB P W Pk Pkh false Qo i
            (pendingMd C γc g.γb ρ (some (uint.nat j)) γ π (1 : Qp).half.half gic gout γt) Pr Hk -∗
          applyThreadQ (γ.withPh ψ) (1 : Qp).half.half s -∗
          |NC={⊤ ∖ ↑ciN, E}=> srvRetired ρ0 ∗ applyThread (γ.withPh ψ) s ∗ dghostVar π.wr (DFrac.own 1) false ∗
            (ghostVar γ.cur (1 : Qp).half.half (futPhys π γB) ={E, ⊤ ∖ ↑ciN}=∗
              ((applyRegd (γ.withPh (futPhys π γB)) ∗ ghostVar p (1 : Qp).half ρ) -∗ withBornWriteB γf key (T.Tk γB i J j)) ∗
              onFs (nameAtFQJ path srvRowShare i J) ∗ backend.inoCur γB.db (1 : Qp).half.half i ∗
              □ (∀ k : w64, ⌜uint.nat k ≤ uint.nat j⌝ -∗ rmTB γf Wlb k))) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro C T Wlb path E
  dsimp only [T, memberRestartPinnedStore]
  iintro Hwr Hwl Hnz Hconf Htk
  icases (withBornWriteB_sep γf key _).1 $$ Htk with ⟨(⟨Hpin, #Hreg, Htk⟩ | Htk), Hfree⟩
  · have h := memberRestartFirst_install c d bl i L γd γf ic ρw γ π j J old D γo F hlive key
    ihave Htk := (withBornWriteB_sep γf key _).2 $$ [$Htk $Hfree]
    imod h $$ Hwr Hwl Hnz Hconf Htk with
      ⟨%g, %γt, %γc, %ρ, %gic, %gout, %Qr, %Qu, %Qo, %hg, #Hcl, %hRet, Hren, Hnew, Hout⟩
    imodintro
    iexists g, ρw, γt, γc, ρ, gic, gout, Qr, Qu, Qo
    iframe Hcl Hpin Hren Hnew
    isplitr; · ipureintro; exact hg
    isplitr; · ipureintro; exact hRet
    iintro %k %γB %P %W %Pk %Pkh %Pr %Hk %ψ %Lk %st Hinv Hoo Hst Hnc
    imod Hout $$ %k %γB %P %W %Pk %Pkh %Pr %Hk %ψ %Lk %st Hreg Hinv Hoo Hst Hnc with
      ⟨Hnc, #Hret, Hst, Hwr, Hclose⟩
    imodintro
    iframe Hnc Hret Hst Hwr
    iintro Hcur
    imod Hclose $$ Hcur with ⟨Hact, Hname, Hino, Hrm⟩
    imodintro
    iframe Hname Hino Hrm
    icases (withBornWriteB_sep γf key _).1 $$ Hact with ⟨Hact, Hfree⟩
    iintro ⟨#Hreg', Hp⟩
    iapply (withBornWriteB_sep γf key _).2
    iframe Hfree
    iunfold memberRestartPinnedTk
    iright
    iunfold memberPinnedTk
    iexists futPhys π γB, ρ
    iframe Hp Hreg'
    iExactEq Hact; rfl
  · have h := memberPinned_install c d bl i L γd γf ic p γ π j J old D γo F hlive key
    ihave Htk := (withBornWriteB_sep γf key _).2 $$ [$Htk $Hfree]
    imod h $$ Hwr Hwl Hnz Hconf Htk with
      ⟨%g, %ρ0, %γt, %γc, %ρ, %gic, %gout, %Qr, %Qu, %Qo, %hg, #Hcl, Hpin, %hRet, Hren, Hnew, Hout⟩
    imodintro
    iexists g, ρ0, γt, γc, ρ, gic, gout, Qr, Qu, Qo
    iframe Hcl Hpin Hren Hnew
    isplitr; · ipureintro; exact hg
    isplitr; · ipureintro; exact hRet
    iintro %k %γB %P %W %Pk %Pkh %Pr %Hk %ψ %Lk %st Hinv Hoo Hst Hnc
    imod Hout $$ %k %γB %P %W %Pk %Pkh %Pr %Hk %ψ %Lk %st Hinv Hoo Hst Hnc with
      ⟨Hnc, #Hret, Hst, Hwr, Hclose⟩
    imodintro
    iframe Hnc Hret Hst Hwr
    iintro Hcur
    imod Hclose $$ Hcur with ⟨Hact, Hname, Hino, Hrm⟩
    imodintro
    iframe Hname Hino Hrm
    iintro Hreg
    ihave Ht := Hact $$ Hreg
    icases (withBornWriteB_sep γf key _).1 $$ Ht with ⟨Ht, Hfree⟩
    iapply (withBornWriteB_sep γf key _).2
    iframe Hfree
    iunfold memberRestartPinnedTk
    iright
    iExactEq Ht; rfl

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
