/- I-F/I-B. At restart, the backend is already open when bootstrapClusterWithWAL
probes the member directory. The running store keeps a claim on the name through
each WriteFile and Remove so its crash proof also covers the intermediate states. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornProbe
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataURemove
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUSnapPure
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUOpen
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Specs.BootOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootSnapPre
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartDMB
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend
open Perennial.EtcdGrove.Robust (osPathS_cleanAbsT nameOk_memberT)

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable {u : Nat} {r : GName × Ino × Option Nat × GName} {owner : Option GName}

/-- I-F. Start the member probe, leaving the running store its half at the same history. -/
theorem bornRunProbe_open (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF)
    (g : DataGB) (γd γf : GName) (WLb : Nat → IProp GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    dataRepB c eqD L g γd γf WLb ∗ ghostVar g.γv (1 : Qp).half (BornPh.running none none u r false owner) ⊢ |==>
      ∃ (R : Roots) (jd jm : Ino) (hm : NamesH) (q : Qp), ⌜(c.dd, jd) ∈ R ∧ RootsOk R⌝ ∗
        Robust.dataPin g.γR R ∗ osPathS (L := Robust.atCtxD L) R (child c.dd go!"member") DFrac.discard jm ∗
        osNames (L := Robust.atCtxD L) jm (.except [go!"snap"]) (DFrac.own (1 : Qp).half) hm ∗
        WalFs.tmpEnt (hG := ⟨G, Robust.atCtxD L⟩) (hm.cur !! go!".touch") ∗
        osCallPerm (L := Robust.atCtxD L) (callKey R c.dd) q ∗
        dataRepB c eqD L g γd γf WLb ∗
        ghostVar g.γv (1 : Qp).half (BornPh.running none (some (jm, hm)) u r false owner) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro ⟨Hrep, Hv⟩
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hd, Hl1, Hl2, Hpv, Hrow, %n, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
  subst hph
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.run, BornPh.inst] at Htr
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.run, dataBodyB, runMemberRest] at Hb
  icases Hb with ⟨%hpr, ⟨%R, %jd, %jm, %js, %i0, %hd, %hm, %hs, %γt, %γk, %γl, %γh, %γc, %nl, %hf, #HpR, #Hcpy, #H1, #H2, #H3,
    Hcd, Htd, Hcm, ⟨Hh, Htm⟩, Hsc, Hdbn, #Hnl, Hpk, #Hps, Htok, Htk, Hc1, Hc2, Hc3, Hlend, Hfr, Hroot⟩, #Hsn, #Hfl⟩
  icases snapCallCB_lend c L R jd hf.1 $$ Hsc with ⟨%q, Hq, Hsc, %hR⟩
  ihave Ht := touchLeft_tmpB L hm $$ Htm
  ihave #Hm := memberPathB L R c.dd jd jm hR hf.1 $$ H1
  imod ghostVar_update_halves (BornPh.running none (some (jm, hm)) u r false owner) g.γv _ _ $$ Hv Hv' with ⟨Hv, Hv'⟩
  imodintro
  iexists R, jd, jm, hm, q
  iframe HpR Hm Hh Ht Hq Hv
  isplitr; · ipureintro; exact ⟨hf.1, hR⟩
  iunfold dataRepB
  iexists d
  iframe Hd Hl1 Hl2 Hpv Hrow
  iexists n
  iframe Hn Hpf
  iexists (BornPh.running none (some (jm, hm)) u r false owner)
  iframe Hv'
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.run, BornPh.inst]
  iframe Htr
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB]
  iframe Hsn Hfl
  isplitr; · ipureintro; exact hpr
  iexists R, jd, jm, js, i0, hd, hm, hs, γt, γk, γl, γh, γc, nl
  iframe HpR Hcpy H1 H2 H3 Hcd Htd Hcm Hsc Hdbn Hnl Hpk Hps Htok Htk Hc1 Hc2 Hc3 Hlend Hfr Hroot
  isplitr; · ipureintro; exact hf
  isimp only [runMemberRest]
  ipureintro; exact True.intro

/-- I-F. A single probe write or unlink advances both the durable history and the code view. -/
theorem bornRunProbe_step (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF)
    (g : DataGB) (γd γf : GName) (WLb : Nat → IProp GF) (J : Ino) (h : NamesH) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    dataRepB c eqD L g γd γf WLb ∗ ghostVar g.γv (1 : Qp).half (BornPh.running none (some (J, h)) u r false owner) ⊢
      osNames (L := Robust.atCtxD L) J (.except [go!"snap"]) (DFrac.own (1 : Qp).half) h ∗
      ∀ h' : NamesH, ⌜touchOk J h h'⌝ -∗
        osNames (L := Robust.atCtxD L) J (.except [go!"snap"]) (DFrac.own (1 : Qp).half) h' ==∗
        dataRepB c eqD L g γd γf WLb ∗ ghostVar g.γv (1 : Qp).half (BornPh.running none (some (J, h')) u r false owner) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro ⟨Hrep, Hv⟩
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hd, Hl1, Hl2, Hpv, Hrow, %n, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
  subst hph
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.run, BornPh.inst] at Htr
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB, runMemberRest] at Hb
  icases Hb with ⟨%hpr, ⟨%R, %jd, %jm, %js, %i0, %hd, %hm, %hs, %γt, %γk, %γl, %γh, %γc, %nl, %hf, #HpR, #Hcpy, #H1, #H2, #H3,
    Hcd, Htd, Hcm, %heq, Hsc, Hdbn, #Hnl, Hpk, #Hps, Htok, Htk, Hc1, Hc2, Hc3, Hlend, Hfr, Hroot⟩, #Hsn, #Hfl⟩
  obtain ⟨ej, eh⟩ := Prod.mk.inj heq
  subst jm; subst hm
  isplitl [Hcm]; · iexact Hcm
  iintro %h' %hok Hcm
  imod ghostVar_update_halves (BornPh.running none (some (J, h')) u r false owner) g.γv _ _ $$ Hv Hv' with ⟨Hv, Hv'⟩
  imodintro
  iframe Hv
  iunfold dataRepB
  iexists d
  iframe Hd Hl1 Hl2 Hpv Hrow
  iexists n
  iframe Hn Hpf
  iexists (BornPh.running none (some (J, h')) u r false owner)
  iframe Hv'
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.run, BornPh.inst]
  iframe Htr
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB]
  iframe Hsn Hfl
  isplitr; · ipureintro; exact hpr
  iexists R, jd, J, js, i0, hd, h', hs, γt, γk, γl, γh, γc, nl
  iframe HpR H1 H2 H3 Hcd Htd Hcm Hsc Hdbn Hnl Hpk Hps Htok Htk Hc1 Hc2 Hc3 Hlend Hfr Hroot
  isplitr; · ipureintro; exact hf
  isplitr
  · isimp only [linkCopy] at Hcpy
    icases Hcpy with ⟨%hl, %hlink, #Hlink⟩
    isimp only [linkCopy]
    iexists hl
    iframe Hlink
    ipureintro
    intro g x e1 e2 K hG hK
    cases e1; cases e2
    exact lvlFactK_step hok (hlink go!"snap" (J, h) rfl rfl K hG hK)
  isimp only [runMemberRest]
  ipureintro; exact True.intro

/-- I-F. Restore the idle run handle after any probe result, including a remaining file. -/
theorem bornRunProbe_close (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF)
    (g : DataGB) (γd γf : GName) (WLb : Nat → IProp GF) (J : Ino) (h : NamesH) (R0 : Roots) (q : Qp) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    dataRepB c eqD L g γd γf WLb ∗ ghostVar g.γv (1 : Qp).half (BornPh.running none (some (J, h)) u r false owner) ∗
      Robust.dataPin g.γR R0 ∗ osNames (L := Robust.atCtxD L) J (.except [go!"snap"]) (DFrac.own (1 : Qp).half) h ∗
      WalFs.tmpEnt (hG := ⟨G, Robust.atCtxD L⟩) (h.cur !! go!".touch") ∗
      osCallPerm (L := Robust.atCtxD L) (callKey R0 c.dd) q ⊢ |==>
      (dataRepB c eqD L g γd γf WLb ∗ ghostVar g.γv (1 : Qp).half (BornPh.running none none u r false owner)) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro ⟨Hrep, Hv, #Hp0, Hh, Ht, Hq⟩
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hd, Hl1, Hl2, Hpv, Hrow, %n, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
  subst hph
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.run, BornPh.inst] at Htr
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB, runMemberRest] at Hb
  icases Hb with ⟨%hpr, ⟨%R, %jd, %jm, %js, %i0, %hd, %hm, %hs, %γt, %γk, %γl, %γh, %γc, %nl, %hf, #HpR, #Hcpy, #H1, #H2, #H3,
    Hcd, Htd, Hcm, %heq, Hsc, Hdbn, #Hnl, Hpk, #Hps, Htok, Htk, Hc1, Hc2, Hc3, Hlend, Hfr, Hroot⟩, #Hsn, #Hfl⟩
  obtain ⟨ej, eh⟩ := Prod.mk.inj heq
  subst jm; subst hm
  ihave %eR := dataPin_agreeB g.γR R0 R $$ Hp0 HpR
  subst R0
  ihave Hsc := snapCallCB_close c L R jd hf.1 q $$ [Hsc Hq]
  · iframe Hsc Hq
  ihave Htm := tmp_touchLeftB L h $$ Ht
  imod ghostVar_update_halves (BornPh.running none none u r false owner) g.γv _ _ $$ Hv Hv' with ⟨Hv, Hv'⟩
  imodintro
  iframe Hv
  iunfold dataRepB
  iexists d
  iframe Hd Hl1 Hl2 Hpv Hrow
  iexists n
  iframe Hn Hpf
  iexists (BornPh.running none none u r false owner)
  iframe Hv'
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.run, BornPh.inst]
  iframe Htr
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.run, dataBodyB]
  iframe Hsn Hfl
  isplitr; · ipureintro; exact hpr
  iexists R, jd, J, js, i0, hd, h, hs, γt, γk, γl, γh, γc, nl
  iframe HpR Hcpy H1 H2 H3 Hcd Htd Hcm Hsc Hdbn Hnl Hpk Hps Htok Htk Hc1 Hc2 Hc3 Hlend Hfr Hroot
  isplitr; · ipureintro; exact hf
  isimp only [runMemberRest]
  iframe Hh Htm

/-- I-F/I-B. The file system may open the born store at each atomic update of the member directory. -/
theorem bornRunProbe_lend (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB) (γd γf : GName)
    (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)] (J : Ino) :
    letI : GooseLocalGS GF := Robust.atCtxD L; letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩;
    dataStoreB c img eqD L g γd γf WLb ⊢
      osNamesLend J (.except [go!"snap"]) (1 : Qp).half (touchOk J)
        (fun h => ghostVar g.γv (1 : Qp).half (BornPh.running none (some (J, h)) u r false owner)) := by
  letI : GooseLocalGS GF := Robust.atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iintro #Hs
  iunfold dataStoreB at Hs
  icases Hs with ⟨#Hinv, -, -⟩
  unfold osNamesLend
  iintro !> %A %h %β %β' %hn %hsplit Hv
  iapply osAUnc_coiter _ _ _ (ghostVar g.γv (1 : Qp).half (BornPh.running none (some (J, h)) u r false owner)) osAuMask
    $$ [] [Hv]
  rotate_left
  · iexact Hv
  iintro !> Hv
  unfold osAUncPre
  iintro Hnc
  imod inv_acc dataBN_sub_osAu $$ Hinv with ⟨Hi, Hcl⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  icases bornRunProbe_step c eqD L g γd γf WLb J h $$ [Hrep Hv] with ⟨Hh, Hk⟩
  · iframe Hrep Hv
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro Hclose
  isplitl [Hh]
  · iexact Hh
  isplitl [Hnc]
  · iexact Hnc
  isplit
  · iintro Hh
    imod Hclose with -
    have hid : touchOk J h h := .inl rfl
    imod Hk $$ %h %hid Hh with ⟨Hrep, Hv⟩
    imod Hcl $$ [Hrep] with -
    · inext; ileft; iexact Hrep
    imodintro
    iexact Hv
  · iintro %o Hβ
    ihave Hβ := (hsplit o) $$ Hβ
    icases Hβ with ⟨%hok, Hn, Hβ'⟩
    imod Hclose with -
    imod Hk $$ %(hn o) %hok Hn with ⟨Hrep, Hv⟩
    imod Hcl $$ [Hrep] with -
    · inext; ileft; iexact Hrep
    imodintro
    try dsimp only
    iframe Hv Hβ'

variable [fu_sem : go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]
variable [server_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-F/I-B. The running store serves the post-open probe and returns the same
ticket, index bound and snapshot handle on success and on error. -/
theorem restartDMB_memberWritable (L : GooseLocalGS GF)
    (hWrite : letI : HeapGS .hasLC GF := ⟨G, Robust.atCtxD L⟩
              go_etcd_io.etcd.client.pkg.v3.fileutil.IsDirWriteable.spec (GF := GF))
    (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (lb : GooseLocalGS GF → GName → Nat → IProp GF) (γ0 : SrvRaft)
    [∀ γf j, Timeless (lb L γf j)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : c.dd = cfg.DataDir') :
    letI : HeapGS .hasLC GF := ⟨G, Robust.atCtxD L⟩
    dataR.memberWritable.spec (restartDMB c img eqD lb γ0 L) cfg := by
  letI : GooseLocalGS GF := Robust.atCtxD L
  letI hG : HeapGS .hasLC GF := ⟨G, Robust.atCtxD L⟩
  intro γd γf γB i D
  simp only [restartDMB]
  iintro %Φ ⟨#Hpkg, Hrun, Hlb, Hsn⟩ HΦ
  iunfold bornRunCode at Hrun
  icases Hrun with ⟨%g, %u, %r, %hx, #Hs, Hv, #Hrh⟩
  ihave #Hh := dataStoreB_hand c img eqD L g γd γf (lb L γf) $$ Hs
  iunfold dataHandB at Hh
  icases Hh with ⟨#Hrest, -⟩
  iunfold restHB at Hrest
  icases Hrest with ⟨#Hos, -, -, %R0, %M0, #Hp0, -, #Hsi, -⟩
  ihave #Hs2 := Hs
  iunfold dataStoreB at Hs2
  icases Hs2 with ⟨#Hinv, %hst, -⟩
  have hlen : (child c.dd go!"member").length < 2 ^ 60 := by
    have h6 : (go!"member" : GoString).length = 6 := by decide
    have := hst.2.2.1
    simp only [child, List.length_append, List.length_cons, h6]
    omega
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  imod inv_acc CoPset.subseteq_top $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  imod bornRunProbe_open c eqD L g γd γf (lb L γf) $$ [Hrep Hv]
    with ⟨%R, %jd, %jm, %h, %q, %hr, #HpR, #Hm, Hh, Ht, Hq, Hrep, Hv⟩
  · iframe Hrep Hv
  imod Hclose $$ [Hrep] with -
  · inext; ileft; iexact Hrep
  ihave %eR := dataPin_agreeB g.γR R0 R $$ Hp0 HpR
  subst R0
  ihave #Hp := rootPathB L R c.dd jd hr.2 hr.1
  icases osPathS_cleanAbsT R c.dd _ jd $$ Hp with ⟨-, %hcl⟩
  icases osPathS_callKey R c.dd _ jd $$ Hp with ⟨-, %hkey⟩
  ihave Hq := osCallPerm_congr q (hkey go!"member").symm $$ Hq
  ihave #HL := bornRunProbe_lend c img eqD L g γd γf (lb L γf) jm $$ Hs
  imodintro
  iframe Hnc
  iapply wp_ncfupd_post _ _ rfl
  rw [← hdd, WalFs.join_child hcl nameOk_memberT]
  have hw := hWrite (child c.dd go!"member") R jm DFrac.discard (.except [go!"snap"])
    (1 : Qp).half (1 : Qp).half q h (fun h => ghostVar g.γv (1 : Qp).half (BornPh.running none (some (jm, h)) u r))
    hlen (by simp [NameSet.Mem]) (Qp.half_add_half 1)
  wp_apply hw $$ [Hq Hh Hv Ht] as %err ⟨#He, -, Hq, %h', Hh, Hv, Ht, -⟩
  · iframe Hq Hh Hv Ht
    iframe #
  iintro Hnc
  ihave Hq := osCallPerm_congr q (hkey go!"member") $$ Hq
  imod inv_acc CoPset.subseteq_top $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  imod bornRunProbe_close c eqD L g γd γf (lb L γf) jm h' R q $$ [Hrep Hv Hh Ht Hq] with ⟨Hrep, Hv⟩
  · iframe Hrep Hv HpR Hh Ht Hq
  imod Hclose $$ [Hrep] with -
  · inext; ileft; iexact Hrep
  imodintro
  iframe Hnc
  iapply HΦ
  iframe He Hlb Hsn
  iunfold bornRunCode
  iexists g, u, r
  iframe Hs Hv Hrh
  ipureintro; exact hx

end Perennial.EtcdGrove.etcd_dist.Skel
