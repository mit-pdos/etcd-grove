/- Lean-first (no Rocq counterpart).

**`bootstrapSnapshot` over the born store at a first start** (Data/K1 leads 32, 34; I-F, I-B, I-S; ledger "the born
store's `bootstrapSnapshot` core", "store-held mode, (d)"). `bootstrap.go:69`, after the two `TouchDirAll`s: from
code's view at `rest none none`, with the member directory made (`memberMadeB`), the store opens (`bornRep_snapOpen`):

* no snapshot directory: the snap window; code calls `bootstrapSnapshot` in its `.lent` mode (at `sn = none`: the
  `mkdir` of `snap` and its probe lent by the store, `bornMkLendS`), and the window closes (`restCB_snapClose`);
* a snapshot directory an earlier attempt left (a crash after `bootstrap.go:211` or after `bootstrapBackend`, before
  `wal.Create`'s rename: the next start has no WAL and may find `member/snap`, `db` included): the pin window, the
  rest arm's raw row pinned at its claim (`bornSnapPin`, a `PinOpenLaw` at `dataBN`); code calls `bootstrapSnapshot`
  in its `.held` mode over the pin (the prefix's two triples, `snapSteps.cleanPinSpec`), and the window closes
  (`bornRep_snapUnpin`).

Either way the view is back at `rest none none` and code has the snapshotter handle (`snapHB`).

Defs tier: lemmas over the callee's spec (`hBS`); no proof of a Go function's `wp_proof`. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornSnapClose
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootSnapPre
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapDirRemoveMatch

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend
open Perennial.EtcdGrove.Robust (atCtxD)

section core
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [fu_sem : go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

theorem osN_sub_dataBNc : (↑osN : CoPset) ⊆ (⊤ : CoPset) \ ↑dataBN := by
  have h2 : (↑dataBN : CoPset) ## ↑Fs.osN := by unfold dataBN Fs.osN; exact ndot_ne_disjoint nroot (by decide)
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => h2 q ⟨hn, hq⟩⟩

/-- (I-S, I-B; Data/K1 lead 34, ledger "store-held mode, (d)" step 3) **The born store's pin of its raw snapshot
directory at `(J, h)`**: code's half of the view at the pin window (`rest none none none (some (J, h))`: the rest arm's
row holds the raw directory at that claim, `snapCrash.rawRow`), the store, and a share of the snapshot row's call
permission at the data root's key (`callKey_snapDirOfU`), which says the snapshot row exists (at `os = none` the root's
whole permission is the rest arm's). -/
def bornSnapPin (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB) (γd γf : GName)
    (WLb : Nat → IProp GF) (J : Ino) (h : NamesH) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(ghostVar g.γv (1 : Qp).half (BornPh.rest none none none (some (J, h))) ∗ dataStoreB c img eqD L g γd γf WLb ∗
    ∃ (R : Roots) (qc : Qp), Robust.dataPin g.γR R ∗ osCallPerm (L := atCtxD L) (callKey R c.dd) qc)

/-- (I-S, I-B; Data/K1 lead 34) **The born store's pin is a pin** (`PinOpenLaw` at `dataBN`): the store's invariant
opened (its crashed side refuted by `notCrashed`), the view at the pin window, the rest arm's row at the snapshot
directory (code's call-permission share refutes `os = none`), its raw directory's claim `dirR` at `(J, h)` out
(`snapDirRawPin_acc`) with the file system's invariants (`restHB`); closed at `h'`, both halves of the view at `(J, h')`. -/
theorem bornSnapPin_openLaw (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (g : DataGB) (γd γf : GName)
    (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)] [backend.FsNoErrAll] :
    letI : GooseLocalGS GF := atCtxD L; letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    snapSteps.PinOpenLaw dataBN (config.snapDirOf c.dd) (bornSnapPin c img eqD L g γd γf WLb) := by
  letI : GooseLocalGS GF := atCtxD L
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  refine ⟨osN_sub_dataBNc, osShN_sub_dataBNc, ?_⟩
  intro J h E hE
  iintro Hlc Hpin Hnc
  iunfold bornSnapPin at Hpin
  icases Hpin with ⟨Hv, #Hs, %R, %qc, #HpR, Hqc⟩
  ihave #Hh := dataStoreB_hand c img eqD L g γd γf WLb $$ Hs
  iunfold dataHandB at Hh
  icases Hh with ⟨#Hrest, -⟩
  iunfold restHB at Hrest
  icases Hrest with ⟨#Hos, #Hab, -, %R0, %M0, #HpR0, -, #Hsi, -⟩
  ihave %eR0 := dataPin_agreeB g.γR R R0 $$ HpR HpR0
  subst eR0
  ihave #Hs2 := Hs
  iunfold dataStoreB at Hs2
  icases Hs2 with ⟨#Hinv, -, -⟩
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hd, Hl1, Hl2, Hpv, Hrow, %n, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
  subst hph
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB] at Hb
  icases Hb with ⟨Hc, Hw⟩
  iunfold restCB at Hc
  icases Hc with ⟨%hpr, %R1, %jd, %hd, %om, %os, %M, %E', %hf, #HpR1, #HpM, Hl0, Hl1', Hos', Hroot⟩
  ihave %eR1 := dataPin_agreeB g.γR R R1 $$ HpR HpR1
  subst eR1
  rcases os with _ | s
  · -------------------------------------------------- no snapshot row: the root's whole permission refutes code's
    iunfold dataRootCBw at Hroot
    icases Hroot with ⟨%jd0, -, Hc⟩
    isimp only [orow_none, rootPermW, winQ, probeQ] at Hc
    iexfalso
    iapply Robust.osCallPerm_one_excl (atCtxD L) (callKey R c.dd) qc
    iframe Hc Hqc
  isimp only [orow_some] at Hos'
  icases Hos' with ⟨%u, %nl, %hW, #Hcl, #Hsp, Hsc, Hdbn, Hdbr, Hraw⟩
  icases snapCrash.snapDirRawPin_acc R (config.snapDirOf c.dd) c.γsd (fun _ _ => iprop(True)) (rmLiveB γf WLb) M E'
      J h $$ Hraw with ⟨Hdir, Hback⟩
  iunfold snapCrash.dirR at Hdir
  icases Hdir with ⟨%q, %qd, %m, Hp, Hcp, Hnm, #Hlb, %hn1, %hn2⟩
  imodintro
  iframe Hnc
  iexists R, q, qd, m
  iframe Hos Hsi Hp Hcp Hnm Hlb
  isplitr; · ipureintro; exact ⟨hn1, hn2⟩
  iintro %h' %q' %qc' %hph' Hp Hcp Hnm
  ihave Hraw := Hback $$ %h' [Hp Hcp Hnm]
  · iunfold snapCrash.dirR
    iexists q', qc', m
    iframe Hp Hcp Hnm Hlb
    ipureintro; exact hph'
  imod ghostVar_update_halves (BornPh.rest none none none (some (J, h'))) g.γv _ _ $$ Hv Hv' with ⟨Hv, Hv'⟩
  imod Hclose $$ [Hd Hl1 Hl2 Hpv Hrow Hn Hpf Hv' Htr Hw Hl0 Hl1' Hsc Hdbn Hdbr Hraw Hroot] with -
  · inext
    ileft
    iunfold dataRepB
    iexists d
    iframe Hd Hl1 Hl2 Hpv Hrow
    iexists n
    iframe Hn Hpf
    iexists (BornPh.rest none none none (some (J, h')))
    iframe Hv'
    isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.run, BornPh.inst]
    isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.inst] at Htr
    iframe Htr
    isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB]
    iframe Hw
    iunfold restCB
    isplitr; · ipureintro; exact hpr
    iexists R, jd, hd, om, some s, M, E'
    isplitr; · ipureintro; exact hf
    iframe HpR HpM Hl0 Hl1' Hroot
    isimp only [orow_some]
    iexists u, nl
    iframe Hcl Hsp Hsc Hdbn Hdbr
    isplitr; · ipureintro; exact hW
    iexact Hraw
  imodintro
  iunfold bornSnapPin
  iframe Hv Hs
  iexists R, qc
  iframe HpR Hqc

/-- (I-S, I-B; Data/K1 lead 34) **The pin window closed**: the view's halves at the pin window `(J, h)` and the leftover
probe file back to the rest arm's raw row (`snapDirRawM_unpin`; with no snapshot row the window holds nothing), the
view at `rest none none`. -/
theorem bornRep_snapUnpin (c : DataNU) (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF)
    (g : DataGB) (γd γf : GName) (WLb : Nat → IProp GF) (J : Ino) (h : NamesH) {E : CoPset} :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ dataRepB c eqD L g γd γf WLb -∗ ghostVar g.γv (1 : Qp).half (BornPh.rest none none none (some (J, h))) -∗
        snapTouchOwn h ={E}=∗
      dataRepB c eqD L g γd γf WLb ∗ ghostVar g.γv (1 : Qp).half (BornPh.rest none none) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro Hrep Hv Ht
  iunfold dataRepB at Hrep
  icases Hrep with ⟨%d, Hd, Hl1, Hl2, Hpv, Hrow, %n, Hn, Hpf, %ph, Hv', Htr, Hb⟩
  icases ghostVar_agree g.γv _ _ _ _ $$ Hv Hv' with %hph
  subst hph
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB] at Hb
  icases Hb with ⟨Hc, Hw⟩
  iunfold restCB at Hc
  icases Hc with ⟨%hpr, %R1, %jd, %hd, %om, %os, %M, %E', %hf, #HpR1, #HpM, Hl0, Hl1', Hos', Hroot⟩
  imod ghostVar_update_halves (BornPh.rest none none) g.γv _ _ $$ Hv Hv' with ⟨Hv, Hv'⟩
  imodintro
  iframe Hv
  iunfold dataRepB
  iexists d
  iframe Hd Hl1 Hl2 Hpv Hrow
  iexists n
  iframe Hn Hpf
  iexists (BornPh.rest none none)
  iframe Hv'
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.run, BornPh.inst]
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, BornPh.inst] at Htr
  iframe Htr
  isimp only [bornTakeRowB, bornModeB, BornPh.mode, dataBodyB]
  iframe Hw
  iunfold restCB
  isplitr; · ipureintro; exact hpr
  iexists R1, jd, hd, om, os, M, E'
  isplitr; · ipureintro; exact hf
  iframe HpR1 HpM Hl0 Hl1' Hroot
  rcases os with _ | s
  · isimp only [orow_none] at Hos'
    isimp only [orow_none]
    iexact Hos'
  isimp only [orow_some] at Hos'
  icases Hos' with ⟨%u, %nl, %hW, #Hcl, #Hsp, Hsc, Hdbn, Hdbr, Hraw⟩
  isimp only [orow_some]
  iexists u, nl
  iframe Hcl Hsp Hsc Hdbn Hdbr
  isplitr; · ipureintro; exact hW
  iapply snapCrash.snapDirRawM_unpin
  iframe Hraw Ht

/-- (I-F, I-B, I-S; Data/K1 lead 32) **`bootstrapSnapshot(cfg)` over the born store at a first start without a
snapshot directory** (`bootstrap.go:69`; see the module docstring): from code's view at `rest none none`, the member
directory made, the view back at `rest none none` and the snapshotter handle `snapHB` (the snapshotter over
`member/snap` and a share of the root's call permission). Both outcomes of the open (Data/K1 lead 34, ledger
"store-held mode, (d)"): no snapshot directory, the `.lent` mode under the snap window; a snapshot directory an earlier
attempt left, the `.held` mode over the store's pin of its raw directory (`bornSnapPin`, `cleanPinSpec`). -/
theorem dataBornSnapshot_modes (L : GooseLocalGS GF)
    (hBS : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; bootstrapSnapshot.specLent (GF := GF))
    (hHeld : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ cfg H γs im rm, bootstrapSnapshot.specAt (GF := GF) cfg (.held H γs im rm))
    (hPin : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ _ : backend.FsNoErrAll, snapSteps.cleanPinSpec (GF := GF))
    (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (γd γf : GName)
    (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : c.dd = cfg.DataDir') (g : DataGB) :
    letI : GooseLocalGS GF := atCtxD L; letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        dataStoreB c img eqD L g γd γf WLb ∗ ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ∗
        memberMadeB c L g }}
      (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.bootstrapSnapshot)) (Val #cfg))
    {{ (ss : Loc), RET #ss; ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ∗ snapHB c L g ss }} := by
  letI : GooseLocalGS GF := atCtxD L
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro %Φ ⟨#Hpkg, #Hz, #Hs, Hv, #Hmm⟩ HΦ
  ihave #Hh := dataStoreB_hand c img eqD L g γd γf WLb $$ Hs
  iunfold dataHandB at Hh
  icases Hh with ⟨#Hrest, -⟩
  iunfold restHB at Hrest
  icases Hrest with ⟨#Hos, #Hab, -, %R', %M0, #HpR', -, #Hsi, -⟩
  ihave #Hs2 := Hs
  iunfold dataStoreB at Hs2
  icases Hs2 with ⟨#Hinv, %hst, -⟩
  obtain ⟨-, hfs, hfit⟩ := hst
  obtain ⟨cx, hcx⟩ := hfs
  have hcS : cx.S = Sf := cx.has.sem_eq.symm.trans Hf.sem_eq
  have hnf : @backend.FsNoErrAll Sf := hcS ▸ cx.ne
  have hlen : c.dd.length < 2 ^ 60 := by have := hfit.1; omega
  have hE := osShN_sub_dataBNc
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  imod inv_acc CoPset.subseteq_top $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  imod bornRep_snapOpen c eqD L g γd γf WLb R' hE $$ Hsi HpR' Hmm Hrep Hv
    with (⟨%jm, %h1, %hf, #HmA, HpM, Hh, Hcp, Hrep, Hv⟩ | ⟨%J, %h, %qc, Hq, Ht, Hrep, Hv⟩)
  rotate_left
  · -------------------------------------------------- a snapshot directory: `.held` over the store's pin
    imod Hclose $$ [Hrep] with -
    · inext; ileft; iexact Hrep
    have hsdl : (config.snapDirOf c.dd).length + 2 ^ 9 ≤ _root_.Perennial.strings.joinMax := by
      have hl := path.joinModel_triple_length c.dd go!"member" go!"snap" (by decide) (by decide)
      unfold config.snapDirOf
      simp [_root_.Perennial.strings.joinMax] at hl ⊢; omega
    have hsd : config.snapDirOf cfg.DataDir' = config.snapDirOf c.dd := by rw [hdd]
    haveI : backend.FsNoErrAll := hnf
    have hC := hPin hnf (config.snapDirOf c.dd) dataBN (bornSnapPin c img eqD L g γd γf WLb)
      (bornSnapPin_openLaw c img eqD L g γd γf WLb)
    imodintro
    iframe Hnc
    iapply wp_ncfupd_post _ _ rfl
    have hS2 := hHeld cfg (snapSteps.pinH (config.snapDirOf c.dd) (bornSnapPin c img eqD L g γd γf WLb)) c.γsd
      (fun _ _ => iprop(True)) (fun _ => iprop(True)) (hdd ▸ hlen) trivial
    simp only [backend.onFs_eq] at hS2
    wp_apply hS2 $$ [Hv Ht Hq] as %ss ⟨#Hss, Hpost⟩
    · iunfold snapSteps.pinH
      iframe #
      isplitr; · ipureintro; exact hC
      isplitr; · ipureintro; exact ⟨hsd, hsd ▸ hsdl⟩
      iexists J, h
      iframe Ht
      iunfold bornSnapPin
      iframe Hv Hs
      iexists R', qc
      iframe HpR' Hq
    iunfold snapSteps.pinH at Hpost
    icases Hpost with ⟨-, %J', %h', Hpin, Ht⟩
    iunfold bornSnapPin at Hpin
    icases Hpin with ⟨Hv, -, %R2, %qc2, #HpR2, Hq⟩
    iintro Hnc
    imod inv_acc CoPset.subseteq_top $$ Hinv with ⟨Hi, Hclose⟩
    imod Hi with (Hrep | ⟨#Hcr, -⟩)
    rotate_left
    · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
    imod bornRep_snapUnpin c eqD L g γd γf WLb J' h' $$ Hrep Hv Ht with ⟨Hrep, Hv⟩
    imod Hclose $$ [Hrep] with -
    · inext; ileft; iexact Hrep
    imodintro
    iframe Hnc
    iapply HΦ
    iframe Hv
    iunfold snapHB
    iexists R2, qc2
    iframe HpR2 Hq
    rw [hdd]
    iexact Hss
  imod Hclose $$ [Hrep] with -
  · inext; ileft; iexact Hrep
  obtain ⟨hR, hclA, hn, hres⟩ := hf
  have hfr := osNames_frac (L := atCtxD L) jm (.only [go!"snap"]) (1 : Qp).half.half (1 : Qp).half.half h1
  rw [Qp.half_add_half] at hfr
  icases hfr.1 $$ Hh with ⟨Hq1, Hq2⟩
  ihave #HL := bornMkLendS c img eqD L g γd γf WLb jm $$ Hs
  imod (osLogLb_0 (L := atCtxD L)) with #Hlb0
  imodintro
  iframe Hnc
  iapply wp_ncfupd_post _ _ rfl
  have hS1 := hBS cfg R' jm (1 : Qp).half.half h1 none 0 (1 : Qp).half.half ((1 : Qp).half + (1 : Qp).half.half)
    (mkLdS c L g jm) (mkLdJS g) (hdd ▸ hlen) (show DirFits cfg.DataDir' from hdd ▸ hfit)
  simp only [backend.onFs_eq] at hS1
  rw [← hdd, WalFs.join_child hclA nameOk_memberB] at hS1
  wp_apply hS1 $$ [HpM Hcp Hq1 Hq2 Hv] as %ss ⟨#Hss, %hm', %js, %hs, %n, %hpost, -, -, -, HpM, Hcp, Hsn, HLd,
      Hjs, HLdJ, #Hlb⟩
  · iframe HpM Hcp Hq1 HL Hlb0
    iframe #
    isplitr; · ipureintro; exact qp_quarters
    isplitl [Hq2 Hv]
    · rw [mkLdS_none c L g jm h1 hn]
      iframe Hq2 Hv HmA
      ipureintro; exact hres
    isimp only [bootSnapPre]
    ipureintro; exact hn
  obtain ⟨hJ1, -, hle, -, -, hC1, hJt, hJo, hJdb⟩ := hpost
  have hcur : ∀ b, hs.cur !! b = none := by
    intro b
    cases hb : hs.cur !! b with
    | none => rfl
    | some v =>
      have hm0 := hJo b (by rw [hb]; rfl)
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hm0
      rcases hm0 with hm0 | hm0
      · rw [hm0, hJt] at hb; cases hb
      · have hJdb' : hs.cur !! go!"db" = none := hJdb
        rw [hm0, hJdb'] at hb; cases hb
  rw [mkLdS_some c L g jm hm' (.dir js) hJ1]
  icases HLd with ⟨HLq, -, -, -⟩
  have hfr' := osNames_frac (L := atCtxD L) jm (.only [go!"snap"]) (1 : Qp).half.half (1 : Qp).half.half hm'
  rw [Qp.half_add_half] at hfr'
  ihave Hsn := hfr'.2 $$ [Hsn HLq]
  · iframe Hsn HLq
  iunfold mkLdJS at HLdJ
  iintro Hnc
  imod inv_acc CoPset.subseteq_top $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  imod bornRep_closeU (E := (⊤ : CoPset) \ ↑dataBN) c eqD L g γd γf WLb none none none (some (true, some (js, hs)))
      none
      iprop(osSharedInv (L := atCtxD L) R' ∗ Robust.dataPin g.γR R' ∗ memberAtB c L g.γR jm ∗
        osPathS (L := atCtxD L) R' (child c.dd go!"member") (DFrac.own (1 : Qp).half.half) jm ∗
        osCallPerm (L := atCtxD L) (callKey R' (child c.dd go!"member")) 1 ∗
        osNames (L := atCtxD L) jm (.only [go!"snap"]) (DFrac.own (1 : Qp).half) hm' ∗
        osNames (L := atCtxD L) js (.except []) (DFrac.own (1 : Qp).half) hs ∗
        osCommitLb (L := atCtxD L) n)
      (osCallPerm (L := atCtxD L) (callKey R' c.dd) (1 : Qp).half)
      (fun n' d => by
        iintro ⟨Hc, H1, H2, H3, H4, H5, H6, H7, H8⟩
        iapply restCB_snapClose c eqD (n' < 3) (bornWin none n') (rmLiveB γf WLb) L g.γR g.γM d R'
          ⟨cx, hcx⟩ hfit jm js hs hm' n hJ1 hle (hC1 trivial) hcur hE $$ H1 H2 H3 Hc H4 H5 H6 H7 H8)
      $$ [Hrep HLdJ HpM Hcp Hsn Hjs] with ⟨Hrep, Hv, Hck⟩
  · iframe Hrep HLdJ HpM Hcp Hsn Hjs Hsi HpR' HmA Hlb
  imod Hclose $$ [Hrep] with -
  · inext; ileft; iexact Hrep
  imodintro
  iframe Hnc
  iapply HΦ
  iframe Hv
  iunfold snapHB
  iexists R', (1 : Qp).half
  iframe HpR' Hck
  rw [hdd]
  iexact Hss

/-- I-S. The full snapshot specification supplies both directory modes. -/
theorem dataBornSnapshot_wp (L : GooseLocalGS GF)
    (hBS : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; bootstrapSnapshot.spec (GF := GF))
    (hPin : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ _ : backend.FsNoErrAll, snapSteps.cleanPinSpec (GF := GF))
    (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (γd γf : GName)
    (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : c.dd = cfg.DataDir') (g : DataGB) :
    letI : GooseLocalGS GF := atCtxD L; letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        dataStoreB c img eqD L g γd γf WLb ∗ ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ∗
        memberMadeB c L g }}
      (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.bootstrapSnapshot)) (Val #cfg))
    {{ (ss : Loc), RET #ss; ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ∗ snapHB c L g ss }} := by
  exact dataBornSnapshot_modes L (G := G)
    (fun cfg R jm qm hm sn nl q r Ld LdJ => hBS cfg (.lent R jm qm hm sn nl q r Ld LdJ))
    (fun cfg H γs im rm => hBS cfg (.held H γs im rm))
    hPin c img eqD γd γf WLb cfg hdd g

/-- I-B, I-S. Bootstrap over the pinned store with the two directory modes available separately. -/
theorem dataBornSnapshotUB_modes (L : GooseLocalGS GF)
    (hBS : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; bootstrapSnapshot.specLent (GF := GF))
    (hHeld : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ cfg H γs im rm, bootstrapSnapshot.specAt (GF := GF) cfg (.held H γs im rm))
    (hPin : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ _ : backend.FsNoErrAll, snapSteps.cleanPinSpec (GF := GF))
    (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : c.dd = cfg.DataDir') (γd : GName)
    (WLb : GName → Nat → IProp GF := fun γf => letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; walLbF (P := skelP) walOf γf)
    [∀ γf j, Timeless (WLb γf j)] :
    letI : GooseLocalGS GF := atCtxD L; letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        isDataStoreUB c img eqD L γd WLb ∗
        ∃ (γf : GName) (g : DataGB), bornPinD γd γf ∗ ⌜gnAtB g γf⌝ ∗ memberMadeB c L g }}
      (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.bootstrapSnapshot)) (Val #cfg))
    {{ (ss : Loc), RET #ss; isDataStoreUB c img eqD L γd WLb ∗
        ∃ (γf : GName) (g : DataGB), bornPinD γd γf ∗ ⌜gnAtB g γf⌝ ∗ snapHB c L g ss }} := by
  letI : GooseLocalGS GF := atCtxD L
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro %Φ ⟨#Hpkg, #Hz, Hst, %γf', %g', #Hpin', %hg', #Hm⟩ HΦ
  iunfold isDataStoreUB at Hst
  icases Hst with ⟨%γf, %g, #Hpin, %hg, #Hs, Hv, Hpc⟩
  ihave %ef := bornPinD_agree γd γf γf' $$ Hpin Hpin'
  subst ef
  obtain rfl := gnAtB_agree hg hg'
  wp_apply (dataBornSnapshot_modes L hBS hHeld hPin c img eqD γd γf (WLb γf) cfg hdd g) $$ [Hv]
    as %ss ⟨Hv, Hh⟩
  · try iframe Hpkg Hz
    try iframe #
    iexact Hv
  iapply HΦ
  isplitl [Hv Hpc]
  · iunfold isDataStoreUB
    iexists γf, g
    iframe Hpin Hs Hv Hpc
    ipureintro; exact hg
  iexists γf, g
  iframe Hpin Hh
  ipureintro; exact hg

/-- (I-F, I-B, I-S; Data/K1 leads 32, 34; the posted client of `dataBornSnapshot_wp`) **`bootstrapSnapshot(cfg)` at
the pre-open handle** (`dataU.bootstrapSnapshot.spec`'s content at `FDB`, at a first start, with or without a snapshot
directory an earlier attempt left): from `isDataStoreUB` with the member directory made at the store pinned to `γd`,
the handle back and the snapshotter handle at the same store. Its callees: `bootstrapSnapshot.spec` (every mode) and
the prefix's triples at every pin (`snapSteps.cleanPinSpec`, `cleanPinSpec_holds`). -/
theorem dataBornSnapshotUB_wp (L : GooseLocalGS GF)
    (hBS : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; bootstrapSnapshot.spec (GF := GF))
    (hPin : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ _ : backend.FsNoErrAll, snapSteps.cleanPinSpec (GF := GF))
    (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : c.dd = cfg.DataDir') (γd : GName)
    (WLb : GName → Nat → IProp GF := fun γf => letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; walLbF (P := skelP) walOf γf)
    [∀ γf j, Timeless (WLb γf j)] :
    letI : GooseLocalGS GF := atCtxD L; letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        isDataStoreUB c img eqD L γd WLb ∗
        ∃ (γf : GName) (g : DataGB), bornPinD γd γf ∗ ⌜gnAtB g γf⌝ ∗ memberMadeB c L g }}
      (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.bootstrapSnapshot)) (Val #cfg))
    {{ (ss : Loc), RET #ss; isDataStoreUB c img eqD L γd WLb ∗
        ∃ (γf : GName) (g : DataGB), bornPinD γd γf ∗ ⌜gnAtB g γf⌝ ∗ snapHB c L g ss }} := by
  exact dataBornSnapshotUB_modes L (G := G)
    (fun cfg R jm qm hm sn nl q r Ld LdJ => hBS cfg (.lent R jm qm hm sn nl q r Ld LdJ))
    (fun cfg H γs im rm => hBS cfg (.held H γs im rm))
    hPin c img eqD cfg hdd γd WLb

/-- I-S, I-W. At `FDB`, the floor pinned by the snapshotter agrees with the one in
`dataInvB`, so its initial WAL bound supplies the remaining field of `snapUB`. -/
theorem dataU.bootstrapSnapshot_holdsB (L : GooseLocalGS GF)
    (hBS : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; bootstrapSnapshot.specLent (GF := GF))
    (hHeld : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ cfg H γs im rm, bootstrapSnapshot.specAt (GF := GF) cfg (.held H γs im rm))
    (hPin : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
      ∀ _ : backend.FsNoErrAll, snapSteps.cleanPinSpec (GF := GF))
    (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : c.dd = cfg.DataDir') (p : BackendPU GF)
    (WLb : GName → Nat → IProp GF := fun γf => letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; walLbF (P := skelP) walOf γf)
    [∀ γf j, Timeless (WLb γf j)] :
    letI : GooseLocalGS GF := atCtxD L; letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    dataU.bootstrapSnapshot.spec (FDB c img eqD p L WLb) cfg := by
  letI : GooseLocalGS GF := atCtxD L
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  intro γd
  simp only [FDB]
  iintro %Φ ⟨#Hpkg, #Hz, ⟨Hst, Hm⟩, #Hboot⟩ HΦ
  iunfold memberMadeUB at Hm
  iapply (dataBornSnapshotUB_modes L hBS hHeld hPin c img eqD cfg hdd γd WLb) $$ [Hst Hm]
  · iframe Hpkg Hz Hst Hm
  iintro !> %ss ⟨Hst, %γf, %g, #Hpin, %hg, Hsnap⟩
  iunfold dataInvB at Hboot
  icases Hboot with ⟨%γf', %g', %w0, #Hpin', %hw, -, #Hwal⟩
  ihave %ef := bornPinD_agree γd γf γf' $$ Hpin Hpin'
  subst ef
  iapply HΦ
  iframe Hst
  iunfold snapUB
  iexists γf, g, w0
  iframe Hpin Hwal Hsnap
  ipureintro; exact ⟨hg, hw.2.1⟩

end core

end Skel
end etcd_dist
end EtcdGrove
end Perennial
