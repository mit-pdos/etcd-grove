/- Lean-first (no Rocq counterpart).

**`bootstrapSnapshot` over the born store at a first start, without a snapshot directory** (Data/K1 lead 32; I-F,
I-B, I-S; ledger "the born store's `bootstrapSnapshot` core: its scope is the first start without a snapshot
directory"). `bootstrap.go:69`, after the two `TouchDirAll`s: from code's view at `rest none none`, with the member
directory made (`memberMadeB`) and no durable `member/snap` (`snapAbsentB`), the snap window opens
(`bornRep_snapOpen`), code calls `bootstrapSnapshot` in its `.lent` mode (`bootstrapSnapshot.specLent`, at
`sn = none`: the `mkdir` of `snap` and its probe lent by the store, `bornMkLendS`), and the window closes
(`restCB_snapClose`): the view back at `rest none none`, the snapshot directory the rest arm's row, and code's
snapshotter handle (`snapHB`).

**Scope (coordinator ruling, 2026-12-13).** The precondition covers only the case with no snapshot directory: a
snapshot directory an earlier attempt left (the open's other outcome) needs the store to lend the raw directory to a
restart-mode call (the store-lent raw-directory restart mode, ledger "call the data store during restart" (d)), which
does not exist yet; `snapAbsentB` refutes that outcome.

Defs tier: lemmas over the callee's spec (`hBS`); no proof of a Go function's `wp_proof`. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornSnapClose
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootSnapPre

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

/-- (I-F; Data/K1 lead 32, ledger "the born store's `bootstrapSnapshot` core") **No snapshot directory** (persistent):
no root of the roots pinned at `γR` at the data directory names `member/snap` durably. What the core's precondition
takes to cover only the first start without a snapshot directory (coordinator ruling, 2026-12-13). -/
def snapAbsentB (c : DataNU) (L : GooseLocalGS GF) (g : DataGB) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(□ ∀ (R : Roots) (jd js : Ino), Robust.dataPin g.γR R -∗ ⌜(c.dd, jd) ∈ R⌝ -∗
    osSpineDur (hG := ⟨G, atCtxD L⟩) jd [go!"member", go!"snap"] js -∗ False)

instance snapAbsentB_persistent (c : DataNU) (L : GooseLocalGS GF) (g : DataGB) :
    Persistent (snapAbsentB c L g) := by
  unfold snapAbsentB; infer_instance

/-- (I-F, I-B, I-S; Data/K1 lead 32) **`bootstrapSnapshot(cfg)` over the born store at a first start without a
snapshot directory** (`bootstrap.go:69`; see the module docstring): from code's view at `rest none none`, the member
directory made and no snapshot directory, the view back at `rest none none` and the snapshotter handle `snapHB`
(the snapshotter over `member/snap` and half the root's call permission). Covers only the case with no snapshot
directory (`snapAbsentB`; coordinator ruling 2026-12-13): an existing one waits for the store-lent raw-directory
restart mode. -/
theorem dataBornSnapshot_wp (L : GooseLocalGS GF)
    (hBS : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; bootstrapSnapshot.specLent (GF := GF))
    (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (γd γf : GName)
    (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : c.dd = cfg.DataDir') (g : DataGB) :
    letI : GooseLocalGS GF := atCtxD L; letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        dataStoreB c img eqD L g γd γf WLb ∗ ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ∗
        memberMadeB c L g ∗ snapAbsentB c L g }}
      (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.bootstrapSnapshot)) (Val #cfg))
    {{ (ss : Loc), RET #ss; ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ∗ snapHB c L g ss }} := by
  letI : GooseLocalGS GF := atCtxD L
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro %Φ ⟨#Hpkg, #Hz, #Hs, Hv, #Hmm, #Habs⟩ HΦ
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
    with (⟨%jm, %h1, %hf, #HmA, HpM, Hh, Hcp, Hrep, Hv⟩ | ⟨⟨%jd, %js, %hr, #Hsp⟩, -, -⟩)
  rotate_left
  · iexfalso
    iunfold snapAbsentB at Habs
    iapply Habs $$ HpR' %hr Hsp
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

/-- (I-F, I-B, I-S; Data/K1 lead 32; the posted client of `dataBornSnapshot_wp`) **`bootstrapSnapshot(cfg)` at the
pre-open handle** (`dataU.bootstrapSnapshot.spec`'s content at `FDB`, at a first start without a snapshot
directory): from `isDataStoreUB` with the member directory made and no snapshot directory at the store pinned to
`γd`, the handle back and the snapshotter handle at the same store. -/
theorem dataBornSnapshotUB_wp (L : GooseLocalGS GF)
    (hBS : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; bootstrapSnapshot.specLent (GF := GF))
    (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : c.dd = cfg.DataDir') (γd : GName) :
    letI : GooseLocalGS GF := atCtxD L; letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        isDataStoreUB c img eqD L γd ∗
        ∃ (γf : GName) (g : DataGB), bornPinD γd γf ∗ ⌜gnAtB g γf⌝ ∗ memberMadeB c L g ∗ snapAbsentB c L g }}
      (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.bootstrapSnapshot)) (Val #cfg))
    {{ (ss : Loc), RET #ss; isDataStoreUB c img eqD L γd ∗
        ∃ (γf : GName) (g : DataGB), bornPinD γd γf ∗ ⌜gnAtB g γf⌝ ∗ snapHB c L g ss }} := by
  letI : GooseLocalGS GF := atCtxD L
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro %Φ ⟨#Hpkg, #Hz, Hst, %γf', %g', #Hpin', %hg', #Hm, #Ha⟩ HΦ
  iunfold isDataStoreUB at Hst
  icases Hst with ⟨%γf, %g, #Hpin, %hg, #Hs, Hv⟩
  ihave %ef := bornPinD_agree γd γf γf' $$ Hpin Hpin'
  subst ef
  obtain rfl := gnAtB_agree hg hg'
  wp_apply (dataBornSnapshot_wp L hBS c img eqD γd γf (walLbF (P := skelP) walOf γf) cfg hdd g) $$ [Hv]
    as %ss ⟨Hv, Hh⟩
  · try iframe Hpkg Hz
    try iframe #
    iexact Hv
  iapply HΦ
  isplitl [Hv]
  · iunfold isDataStoreUB
    iexists γf, g
    iframe Hpin Hs Hv
    ipureintro; exact hg
  iexists γf, g
  iframe Hpin Hh
  ipureintro; exact hg

end core

end Skel
end etcd_dist
end EtcdGrove
end Perennial
