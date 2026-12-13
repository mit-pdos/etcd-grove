/- Lean-first (no Rocq counterpart).

**The born store's boot operations at `FDB`** (Data/K1 lead 22; I-F, I-B; T1's assignment #92 7665628331): the
`DataUI` laws of `skel/Specs/BootOps.lean` that the fresh-start walk (W02) takes of the data store, at the born store's
realization `FDB` (`DataBornFreshUI.lean`, agy-1's step 3), each over the representation-level triple of the born store
(`DataBornTouch.lean`, `DataBornRemove.lean`, ...).

* `dataU.touchData_holdsB`: `TouchDirAll(cfg.DataDir)` (`bootstrap.go:63`) over `dataBornTouchData_wp`: the pre-open
  handle `isDataStoreUB` in, the same handle back on success (no abstract change), a printable error otherwise.
* `snapHB`/`snapUB` (Data/K1 lead 23, proposed #92 7666083999 as `FDB.snapU`; codex-1 agreed on `snapHB`'s shape,
  7666105875): the snapshotter handle `bootstrapSnapshot` gives; `snapUB_is` is `dataU.snapIs.law`'s content.
* `dataBornRemoveFDB_wp`: `removeBackendDurably(cfg)` (`bootstrap.go:93`) over `dataBornRemove_wp`, from
  `isDataStoreUB ∗ snapUB` (`dataU.removeBackendDurably.spec` at `FDB` once `FDB.snapU := snapUB c L`).

Defs tier: theorems over the Go calls that take their callees' specs as hypotheses (as `DataUTouchS.lean`'s
`dataU.touchData_holds` at `FDU`); no `wp_proof`. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornMk
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornFreshUI
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornRemove

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend
open Perennial.EtcdGrove.Robust (atCtxD WalAbs)

section top
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [fu_sem : go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **`dataU.touchData.spec` at the born store's realization `FDB`** (I-F, I-B; `bootstrap.go:63`, W02's D53): the
pre-open handle `isDataStoreUB` (the store pinned to `γd`, code's view at `rest none none`) is `CodeDB` at the pin's
floor name; `dataBornTouchData_wp` probes the data directory under the rest arm's window and gives `CodeDB` back, at a
generation whose names the store's invariant ties to the same floor name (`gnAtB`), so the handle is back
(`isDataStoreUD = isDataStoreUB` at `FDB`). On an error, nothing but the error's printability (the spec's error arm). -/
theorem dataU.touchData_holdsB (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : c.dd = cfg.DataDir')
    (hT : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; fileutil.TouchDirAll.spec (GF := GF)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    dataU.touchData.spec (FDB c img eqD p L) cfg := by
  letI : GooseLocalGS GF := atCtxD L
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  intro γd
  simp only [FDB]
  iintro %Φ ⟨#Hpkg, #Hz, Hst⟩ HΦ
  iunfold isDataStoreUB at Hst
  icases Hst with ⟨%γf, %g, #Hpin, %hg, #Hs, Hv⟩
  wp_apply (dataBornTouchData_wp L hT c img eqD γd γf (walLbF (P := skelP) walOf γf) cfg hdd) $$ [Hv]
    as %err ⟨Hc, Her⟩
  · try iframe Hpkg Hz
    try iframe #
    iunfold CodeDB
    iexists g
    iframe Hs Hv
  iunfold CodeDB at Hc
  icases Hc with ⟨%g', #Hs', Hv'⟩
  ihave #Hs2 := Hs'
  iunfold dataStoreB at Hs2
  icases Hs2 with ⟨-, %hst, -⟩
  iapply HΦ
  icases Her with (⟨%he, Hfe⟩ | %he)
  · iright
    isplitr; · ipureintro; exact he
    iexact Hfe
  · ileft
    isplitr; · ipureintro; exact he
    iunfold isDataStoreUB
    iexists γf, g'
    iframe Hpin Hs' Hv'
    ipureintro; exact hst.1

/-- (I-S, I-F; Data/K1 lead 23, #92 7666083999, codex-1 7666105875) **The born store's snapshotter handle, its common
core** (first start and restart): the data roots' pin `g.γR` at `R`, code's fraction `q` of the root's call permission
(once `member/snap` exists the rest arm keeps the other part in its snapshot row, `snapCallCB`/`dataSnapCall`, at the
same key: `callKey R (snapDirOf c.dd) = callKey R c.dd`; at `os = none` the root's whole permission is the rest arm's
`rootPermW`, so code's fraction says the snapshot directory exists), and the snapshotter over `member/snap`
(`bootstrap.go:256`, `snap.New`). -/
def snapHB (c : DataNU) (L : GooseLocalGS GF) (g : DataGB) (ss : Loc) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(∃ (R : Roots) (q : Qp), Robust.dataPin g.γR R ∗ osCallPerm (L := atCtxD L) (callKey R c.dd) q ∗
    snap.isSnapshotter ss (config.snapDirOf c.dd))

/-- (I-S, I-F; Data/K1 lead 23) **The born store's snapshotter handle at a first start** (`DataUI.snapU` of `FDB`, as
proposed): `snapHB` at the store pinned to `γd` (`bornPinD`, `gnAtB`), with the boot WAL pin at no record (`noRecord w0`:
the first start's; the restart specialization takes `snapHB` without it, codex-1 7666058090). -/
def snapUB (c : DataNU) (L : GooseLocalGS GF) (γd : GName) (ss : Loc) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(∃ (γf : GName) (g : DataGB) (w0 : WalAbs), bornPinD γd γf ∗ ⌜gnAtB g γf ∧ noRecord w0⌝ ∗
    □ walBootPin γf w0 ∗ snapHB c L g ss)

/-- (I-S) `dataU.snapIs.law`'s content at `snapUB`: the snapshotter over the member's snapshot directory, the handle
kept. -/
theorem snapUB_is (c : DataNU) (L : GooseLocalGS GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hdd : c.dd = cfg.DataDir') (γd : GName) (ss : Loc) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ snapUB c L γd ss -∗ □ snap.isSnapshotter ss (config.snapDirOf cfg.DataDir') ∗ snapUB c L γd ss := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro H
  iunfold snapUB at H
  icases H with ⟨%γf, %g, %w0, #Hpin, %hg, #HB0, Hh⟩
  iunfold snapHB at Hh
  icases Hh with ⟨%R, %q, #HpR, Hq, #Hss⟩
  isplitr
  · rw [← hdd]; imodintro; iexact Hss
  iunfold snapUB
  iexists γf, g, w0
  iframe Hpin HB0
  isplitr; · ipureintro; exact hg
  iunfold snapHB
  iexists R, q
  iframe HpR Hq Hss

/-- (I-F; Data/K1 leads 23, 25; codex-1 7666210147, the posted `isDataStoreUM := isDataStoreUB ∗ memberMadeB`)
**The member directory made** (persistent): the data directory `jd`, a root of the machine's roots pinned at the store's
`g.γR`, names `member` durably (`osSpineDur jd [member] jm`: the discarded `.only [member]` claim naming `jm` and its
crash promise). `touchMember`'s post; `bootstrapSnapshot`'s core reads the rest arm's member level as present from it
(`memberMadeB_lvl`). -/
def memberMadeB (c : DataNU) (L : GooseLocalGS GF) (g : DataGB) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(∃ (R : Roots) (jd jm : Ino), Robust.dataPin g.γR R ∗ ⌜(c.dd, jd) ∈ R⌝ ∗
    osSpineDur (hG := ⟨G, atCtxD L⟩) jd [go!"member"] jm)

instance memberMadeB_persistent (c : DataNU) (L : GooseLocalGS GF) (g : DataGB) :
    Persistent (memberMadeB c L g) := by
  unfold memberMadeB; infer_instance

/-- (I-F; Data/K1 lead 25) **`memberMadeB`'s client: the rest arm's member level is present** (the minimal consumer
posted with it): against the data directory's level row (`lvlRow … member om w pk`) at the same pinned roots, the member
directory exists (`om ≠ none`). At `om = none` the level holds the whole claim (`.except []`) or its link claim names
nothing (`linkPend`), and either meets the discarded `.only [member]` claim naming a directory (`osNames_overlap`).
Mask: `osShN`; no later credit. -/
theorem memberMadeB_lvl (c : DataNU) (L : GooseLocalGS GF) (g : DataGB) (R : Roots) (hR : RootsOk R) (jd : Ino)
    (hrd : (c.dd, jd) ∈ R) (hd : NamesH) (om : Option (Ino × NamesH)) (w pk : Bool) {top : Bool}
    {gc : Option GoString} {kq : Option Qp} {E : CoPset} (hE : ↑osShN ⊆ E) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ osSharedInv (L := atCtxD L) R -∗ Robust.dataPin g.γR R -∗ memberMadeB c L g -∗
      lvlRow L jd hd go!"member" om w pk top gc kq ={E}=∗ ⌜om ≠ none⌝ ∗ lvlRow L jd hd go!"member" om w pk top gc kq := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hsi #HpR #Hm Hl
  iunfold memberMadeB at Hm
  icases Hm with ⟨%R', %jd', %jm, #HpR', %hrd', #Hsp⟩
  ihave %eR := dataPin_agreeB g.γR R R' $$ HpR HpR'
  subst eR
  obtain rfl := roots_root_unique R hR c.dd jd jd' hrd hrd'
  rw [osSpineDur_cons]
  icases Hsp with ⟨%h, %J, #Hn, %hJ, -, -⟩
  rcases om with _ | x
  rotate_left
  · imodintro; iframe Hl; ipureintro; simp
  have hm : (NameSet.only [go!"member"]).Mem go!"member" := by simp [NameSet.Mem]
  cases pk
  · isimp only [lvlRow_none] at Hl
    icases Hl with ⟨%hp, Hc, Ht, -⟩
    imod osNames_overlap R jd _ _ _ _ _ _ go!"member" (by simp [NameSet.Mem]) hm hE
      $$ Hsi Hc Hn with ⟨%he, -, -⟩
    exact absurd he.1 (by simp)
  · isimp only [lvlRow_pend] at Hl
    icases Hl with ⟨%hp, Hc, Ht, %h1, ⟨%hlp, -⟩, Hk⟩
    imod osNames_overlap R jd _ _ _ _ _ _ go!"member" hm hm hE $$ Hsi Hk Hn with ⟨%he, -, -⟩
    have := hlp.1
    rw [he.2, hJ] at this
    cases this

/-- (I-F, I-B; Data/K1 lead 28, ledger "the mkdir window") **`TouchDirAll(cfg.MemberDir())` over the born store at
rest** (`bootstrap.go:67`; `dataU.touchMember.spec`'s content at `FDB`): from code's view at `rest none none`,
* the member directory missing (`bornRep_probeLendM`'s left disjunct): code holds half the member link claim, naming
  nothing, and calls `TouchDirAll`'s `.absent` at a quarter, its other quarter in the lender's state (`mkLdB`), the
  store lending its half with it to the `mkdir` (`bornMkLend`) and the new directory's probe (at the link window). On
  success the link closes (`restCB_linkClose`: the joined claim, committed, is the durable link) and then the probe
  window (`restCB_probeCloseM`); on an error the window stays open and code keeps nothing (the walk exits);
* the member directory present: its probe window (`bornProbeLend`, `restCB_probeCloseM`), the durable link the
  store's.
On success code's view is back at `rest none none` with `memberMadeB`. -/
theorem dataBornTouchMember_wp (L : GooseLocalGS GF)
    (hT : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; fileutil.TouchDirAll.spec (GF := GF))
    (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (γd γf : GName)
    (WLb : Nat → IProp GF) [∀ j, Timeless (WLb j)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : c.dd = cfg.DataDir') (g : DataGB) :
    letI : GooseLocalGS GF := atCtxD L; letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk cfg.Logger' ∗
        dataStoreB c img eqD L g γd γf WLb ∗ ghostVar g.γv (1 : Qp).half (BornPh.rest none none) }}
      (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #cfg.Logger'))
        (Val #(path.joinModel [cfg.DataDir', go!"member"])))
    {{ (err : GoInterface), RET #err;
        (⌜err = GoInterface.nil⌝ ∗ ghostVar g.γv (1 : Qp).half (BornPh.rest none none) ∗ memberMadeB c L g) ∨
        (⌜err ≠ GoInterface.nil⌝ ∗ fmtErrorOk err) }} := by
  letI : GooseLocalGS GF := atCtxD L
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro %Φ ⟨#Hpkg, #Hz, #Hs, Hv⟩ HΦ
  ihave #Hh := dataStoreB_hand c img eqD L g γd γf WLb $$ Hs
  iunfold dataHandB at Hh
  icases Hh with ⟨#Hrest, -⟩
  iunfold restHB at Hrest
  icases Hrest with ⟨#Hos, #Hab, -, %R', %M0, #HpR', -, #Hsi, -⟩
  ihave #Hs2 := Hs
  iunfold dataStoreB at Hs2
  icases Hs2 with ⟨#Hinv, %hst, -⟩
  obtain ⟨-, -, hfit⟩ := hst
  have hlen : (child c.dd go!"member").length < 2 ^ 60 := by
    have h6 : (go!"member" : GoString).length = 6 := by decide
    have := hfit.1
    simp only [child, List.length_append, List.length_cons, h6]
    omega
  have hE := osShN_sub_dataBNc
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  imod inv_acc CoPset.subseteq_top $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  imod bornRep_probeLendM c eqD L g γd γf WLb R' hE $$ Hsi HpR' Hrep Hv
    with (⟨%jd, %h1, %hf, Hp, Hh, Hq, Hrep, Hv⟩ |
      ⟨%R, %jd, %jm, %hm, %b, %q, %hr, #HpR, #HpD, #HpM, #HsM, Hh, Ht, Hq, Hrep, Hv⟩)
  · -------------------------------------------------- the member directory missing: the `mkdir`
    imod Hclose $$ [Hrep] with -
    · inext; ileft; iexact Hrep
    obtain ⟨hr, hR, hn, hlp⟩ := hf
    icases osPathS_cleanAbsB L R' c.dd _ jd $$ Hp with ⟨Hp, %hclA⟩
    have hfr := osNames_frac (L := atCtxD L) jd (.only [go!"member"]) (1 : Qp).half.half (1 : Qp).half.half h1
    rw [Qp.half_add_half] at hfr
    icases hfr.1 $$ Hh with ⟨Hq1, Hq2⟩
    ihave #HL := bornMkLend c img eqD L g γd γf WLb R' hR jd hr $$ [Hs HpR']
    · iframe Hs HpR'
    imod (osLogLb_0 (L := atCtxD L)) with #Hlb0
    imodintro
    iframe Hnc
    iapply wp_ncfupd_post _ _ rfl
    have hT1 := hT cfg.Logger' R' (child c.dd go!"member") (.absent jd c.dd go!"member" 0)
      (DFrac.own (1 : Qp).half) 1 (.only [go!"member"]) (1 : Qp).half.half ((1 : Qp).half + (1 : Qp).half.half) h1
      (mkLdB L g jd) (mkLdJB g) hlen qp_quarters ⟨rfl, nameOk_memberB, rfl, hn, _, rfl⟩
    simp only [TouchAt.ino, TouchAt.base] at hT1
    rw [← hdd, WalFs.join_child hclA nameOk_memberB]
    wp_apply hT1 $$ [Hp Hq Hq1 Hq2 Hv] as %err ⟨#Hfe, Hp, Hq, %h', Hh, HLd, Hres⟩
    · rw [mkLdB_none L g jd h1 hn]
      iframe Hp Hq Hq1 Hq2 Hv HL Hlb0
      iframe #
      ipureintro; exact hlp.2.2
    icases Hres with (⟨%hne, Hfe', -, -⟩ | ⟨%he, %hJ, %J, %n, %hpost, HJ, HLdJ, #Hcn⟩)
    · ------------------------------------------------ an error: the window stays open
      iintro Hnc
      imodintro
      iframe Hnc
      iapply HΦ
      iright
      isplitr; · ipureintro; exact hne
      iexact Hfe'
    obtain ⟨hmJ, -, hnx, -, hJcur, -⟩ := hpost
    ihave Hl := mkLdB_quarter L g jd h' _ hmJ $$ HLd
    have hfr' := osNames_frac (L := atCtxD L) jd (.only [go!"member"]) (1 : Qp).half.half (1 : Qp).half.half h'
    rw [Qp.half_add_half] at hfr'
    ihave Hh := hfr'.2 $$ [Hh Hl]
    · iframe Hh Hl
    iunfold mkLdJB at HLdJ
    have ht : hJ.cur !! go!".touch" = none := by rw [hJcur]; rfl
    iintro Hnc
    imod inv_acc CoPset.subseteq_top $$ Hinv with ⟨Hi, Hclose⟩
    imod Hi with (Hrep | ⟨#Hcr, -⟩)
    rotate_left
    · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
    imod bornRep_closeU (E := (⊤ : CoPset) \ ↑dataBN) c eqD L g γd γf WLb none (some (true, hJ, 1, J, false))
      (some (true, hJ, 1, J, false)) (some (false, none)) none
      iprop(osSharedInv (L := atCtxD L) R' ∗ Robust.dataPin g.γR R' ∗
        osPathS (L := atCtxD L) R' c.dd (DFrac.own (1 : Qp).half) jd ∗
        osNames (L := atCtxD L) jd (.only [go!"member"]) (DFrac.own (1 : Qp).half) h' ∗
        osCommitLb (L := atCtxD L) n)
      (osSpineDur (hG := ⟨G, atCtxD L⟩) jd [go!"member"] J)
      (fun n' d => by
        iintro ⟨Hc, Hsi', Hpin, Hpa, Hn', Hl'⟩
        iapply restCB_linkClose c eqD (n' < 3) (bornWin none n') (rmLiveB γf WLb) L g.γR g.γM d
          (some (true, hJ, 1, J, false)) rfl (fun x hx => by cases hx; rfl) R' hR jd J hr h' n hmJ hnx hE
          $$ Hsi' Hpin Hc Hpa Hn' Hl')
      $$ [Hrep HLdJ Hp Hh] with ⟨Hrep, Hv, #Hsp⟩
    · iframe Hrep HLdJ Hp Hh Hsi HpR' Hcn
    imod bornRep_closeG (k := none) (k' := none) c eqD L g γd γf WLb none (some (true, hJ, 1, J, false)) none
      iprop(Robust.dataPin g.γR R' ∗
        osNames (L := atCtxD L) J (.except []) (DFrac.own (1 : Qp).half) hJ ∗
        WalFs.tmpEnt (hG := ⟨G, atCtxD L⟩) (hJ.cur !! go!".touch") ∗
        osCallPerm (L := atCtxD L) (callKey R' c.dd) 1)
      (fun n' d => by
        iintro ⟨Hc, Hx⟩
        have hcl := restCB_probeCloseM c eqD (n' < 3) (bornWin none n') (rmLiveB γf WLb) L g.γR g.γM d hJ 1 J false R'
        simp only [probeN, Bool.false_eq_true, ↓reduceIte] at hcl
        iapply hcl $$ [Hc Hx]
        icases Hx with ⟨H1, H2, H3, H4⟩
        iframe Hc H1 H2 H3 H4) $$ [Hrep Hv HJ Hq] with ⟨Hrep, Hv⟩
    · iframe Hrep Hv HJ Hq HpR'
      rw [ht]
      simp only [WalFs.tmpEnt]
      try iempintro
    imod Hclose $$ [Hrep] with -
    · inext; ileft; iexact Hrep
    imodintro
    iframe Hnc
    iapply HΦ
    ileft
    isplitr; · ipureintro; exact he
    iframe Hv
    iunfold memberMadeB
    iexists R', jd, J
    iframe HpR' Hsp
    ipureintro; exact hr
  · -------------------------------------------------- the member directory present: its probe
    imod Hclose $$ [Hrep] with -
    · inext; ileft; iexact Hrep
    icases dataPin_agreeB g.γR R' R $$ HpR' HpR with %eR
    subst eR
    icases osPathS_cleanAbsB L R' c.dd _ jd $$ HpD with ⟨-, %hclA⟩
    icases osPathS_callKey (L := atCtxD L) R' c.dd _ jd $$ HpD with ⟨-, %hck⟩
    ihave #HL := bornProbeLend c img eqD L g γd γf WLb true go!"snap" q jm b
      (fun n d h => restCB_probeFocusM c eqD (n < 3) (bornWin none n) (rmLiveB γf WLb) L g.γR g.γM d h q jm b) $$ Hs
    imod (osLogLb_0 (L := atCtxD L)) with #Hlb0
    imodintro
    iframe Hnc
    iapply wp_ncfupd_post _ _ rfl
    have hT1 := hT cfg.Logger' R' (child c.dd go!"member") (.dir jm 0) DFrac.discard q (probeN go!"snap" b)
      (1 : Qp).half (1 : Qp).half hm (fun h => ghostVar g.γv (1 : Qp).half (BornPh.rest none (some (true, h, q, jm, b))))
      (fun _ _ => iprop(True)) hlen (Qp.half_add_half 1) (probeN_touch _ b (by decide))
    simp only [TouchAt.ino, TouchAt.base] at hT1
    rw [hck] at hT1
    rw [← hdd, WalFs.join_child hclA nameOk_memberB]
    wp_apply hT1 $$ [Hq Hh Ht Hv] as %terr ⟨#Hfe, -, Hq, %h', Hh, Hv, Ht', %hpo, -⟩
    · iframe Hq Hh Ht Hv
      iframe #
    iintro Hnc
    imod inv_acc CoPset.subseteq_top $$ Hinv with ⟨Hi, Hclose⟩
    imod Hi with (Hrep | ⟨#Hcr, -⟩)
    rotate_left
    · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
    imod bornRep_closeG (k := none) (k' := none) c eqD L g γd γf WLb none (some (true, h', q, jm, b)) none
      iprop(Robust.dataPin g.γR R' ∗
        osNames (L := atCtxD L) jm (probeN go!"snap" b) (DFrac.own (1 : Qp).half) h' ∗
        WalFs.tmpEnt (hG := ⟨G, atCtxD L⟩) (h'.cur !! go!".touch") ∗
        osCallPerm (L := atCtxD L) (callKey R' c.dd) q)
      (fun n' d => by
        iintro ⟨Hc, Hx⟩
        iapply restCB_probeCloseM c eqD (n' < 3) (bornWin none n') (rmLiveB γf WLb) L g.γR g.γM d h' q jm b R' $$
          [Hc Hx]
        icases Hx with ⟨H1, H2, H3, H4⟩
        iframe Hc H1 H2 H3 H4) $$ [Hrep Hv Hh Ht' Hq] with ⟨Hrep, Hv⟩
    · iframe Hrep Hv Hh Ht' Hq HpR'
    imod Hclose $$ [Hrep] with -
    · inext; ileft; iexact Hrep
    imodintro
    iframe Hnc
    iapply HΦ
    cases terr with
    | ok e =>
      iright
      isplitr
      · ipureintro; intro hc; cases hc
      iapply fmtErrorOkOrNil_ne _ (by intro hc; cases hc) $$ Hfe
    | nil =>
      ileft
      isplitr; · ipureintro; rfl
      iframe Hv
      iunfold memberMadeB
      iexists R', jd, jm
      iframe HpR' HsM
      ipureintro; exact hr.1

/-- (I-F, I-B; Data/K1 lead 28; the posted client of `dataBornTouchMember_wp`) **`TouchDirAll(cfg.MemberDir())` at the
pre-open handle**: from `isDataStoreUB` (at `FDB`, `isDataStoreUD`), on success the handle back with the member
directory made at the store pinned to `γd` (agy-1's γd-keyed `memberMadeUB`'s content, #92 7666910684); on an error
the error's printability. -/
theorem dataBornTouchMemberUB_wp (L : GooseLocalGS GF)
    (hT : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; fileutil.TouchDirAll.spec (GF := GF))
    (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : c.dd = cfg.DataDir') (γd : GName) :
    letI : GooseLocalGS GF := atCtxD L; letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ zapLoggerOk cfg.Logger' ∗
        isDataStoreUB c img eqD L γd }}
      (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.TouchDirAll)) (Val #cfg.Logger'))
        (Val #(path.joinModel [cfg.DataDir', go!"member"])))
    {{ (err : GoInterface), RET #err;
        (⌜err = GoInterface.nil⌝ ∗ isDataStoreUB c img eqD L γd ∗
          ∃ (γf : GName) (g : DataGB), bornPinD γd γf ∗ ⌜gnAtB g γf⌝ ∗ memberMadeB c L g) ∨
        (⌜err ≠ GoInterface.nil⌝ ∗ fmtErrorOk err) }} := by
  letI : GooseLocalGS GF := atCtxD L
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro %Φ ⟨#Hpkg, #Hz, Hst⟩ HΦ
  iunfold isDataStoreUB at Hst
  icases Hst with ⟨%γf, %g, #Hpin, %hg, #Hs, Hv⟩
  wp_apply (dataBornTouchMember_wp L hT c img eqD γd γf (walLbF (P := skelP) walOf γf) cfg hdd g) $$ [Hv]
    as %err Her
  · try iframe Hpkg Hz
    try iframe #
    iexact Hv
  iapply HΦ
  icases Her with (⟨%he, Hv, #Hm⟩ | ⟨%he, Hfe⟩)
  · ileft
    isplitr; · ipureintro; exact he
    isplitl [Hv]
    · iunfold isDataStoreUB
      iexists γf, g
      iframe Hpin Hs Hv
      ipureintro; exact hg
    iexists γf, g
    iframe Hpin Hm
    ipureintro; exact hg
  · iright
    isplitr; · ipureintro; exact he
    iexact Hfe

/-- **`dataU.touchMember.spec` at the born store's realization `FDB`** (I-F, I-B; `bootstrap.go:67`): over
`dataBornTouchMemberUB_wp`, the made member directory dropped (`FDB.isDataStoreUM = isDataStoreUB` until agy-1's
`isDataStoreUB ∗ memberMadeUB` lands). -/
theorem dataU.touchMember_holdsB (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : c.dd = cfg.DataDir')
    (hT : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; fileutil.TouchDirAll.spec (GF := GF)) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    dataU.touchMember.spec (FDB c img eqD p L) cfg := by
  letI : GooseLocalGS GF := atCtxD L
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  intro γd
  simp only [FDB]
  iintro %Φ ⟨#Hpkg, #Hz, Hst⟩ HΦ
  wp_apply (dataBornTouchMemberUB_wp L hT c img eqD cfg hdd γd) $$ [Hst] as %err Her
  · try iframe Hpkg Hz
    try iframe #
    iexact Hst
  iapply HΦ
  icases Her with (⟨%he, Hst, -⟩ | ⟨%he, Hfe⟩)
  · ileft
    isplitr; · ipureintro; exact he
    iexact Hst
  · iright
    isplitr; · ipureintro; exact he
    iexact Hfe

theorem dataMB_sub : dataMB ⊆ (⊤ : CoPset) \ ↑dataBN := by
  intro x hx
  obtain ⟨hx1, -⟩ := Iris.Std.LawfulSet.mem_diff.1 hx
  obtain ⟨-, hx3⟩ := Iris.Std.LawfulSet.mem_diff.1 hx1
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, hx3⟩

/-- **`removeBackendDurably(cfg)` at the born store's first-start handles** (I-F, I-B; `bootstrap.go:93`, W02's D53/D54):
from the pre-open handle `isDataStoreUB` and the snapshotter handle `snapUB` (the same store by `bornPinD_agree`,
`gnAtB_agree`), `dataBornRemove_wp` at the boot WAL pin (`noRecord w0`) and code's call permission, under the
deployment's no-error premise on the backend path (`hne`); both handles back, and the client's update `d ↦ d.removed`
committed. With `FDB.snapU := snapUB c L` this is `dataU.removeBackendDurably.spec (FDB …)` at `FDB.M = dataMB`. -/
theorem dataBornRemoveFDB_wp (L : GooseLocalGS GF)
    (hspec : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; EtcdGrove.removeBackendDurably.spec (GF := GF))
    (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hdd : c.dd = cfg.DataDir')
    (hne : FsNoErrOn (backendPathsOf c.dd)) (γd : GName) (ss : Loc) (Q : DA → Unit → IProp GF) :
    letI : GooseLocalGS GF := atCtxD L; letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        isDataStoreUB c img eqD L γd ∗ snapUB c L γd ss ∗
        osAUncX (L := atCtxD L) (fun d => dataAbsU (GF := GF) γd (1 : Qp).half d)
          (fun d (_ : Unit) => dataAbsU (GF := GF) γd (1 : Qp).half d.removed) Q dataMB }}
      (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.removeBackendDurably)) (Val #cfg))
    {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ isDataStoreUB c img eqD L γd ∗ snapUB c L γd ss ∗
        ∃ d, Q d () }} := by
  letI : GooseLocalGS GF := atCtxD L
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro %Φ ⟨#Hpkg, #Hz, Hst, Hsn, Hau⟩ HΦ
  iunfold isDataStoreUB at Hst
  icases Hst with ⟨%γf, %g, #Hpin, %hg, #Hs, Hv⟩
  iunfold snapUB at Hsn
  icases Hsn with ⟨%γf', %g', %w0, #Hpin', ⟨%hg', %hw0⟩, #HB0, Hh⟩
  ihave %ef := bornPinD_agree γd γf γf' $$ Hpin Hpin'
  subst ef
  obtain rfl := gnAtB_agree hg hg'
  iunfold snapHB at Hh
  icases Hh with ⟨%R, %q, #HpR, Hq, #Hss⟩
  wp_apply (dataBornRemove_wp L hspec c img eqD g γd γf (walLbF (P := skelP) walOf γf) w0 hw0 cfg hdd hne dataMB
      dataMB_sub Q) $$ [Hv Hq Hau] as %err ⟨%he, Hv, ⟨%R', %q', #HpR', Hq'⟩, HQ⟩
  · try iframe Hpkg Hz
    try iframe #
    iframe Hv Hau
    first
      | (iexists q; iframe Hq)
      | (iexists R, q; iframe HpR Hq)
      | iframe Hq
  iapply HΦ
  isplitr; · ipureintro; exact he
  isplitl [Hv]
  · iunfold isDataStoreUB
    iexists γf, g
    iframe Hpin Hs Hv
    ipureintro; exact hg
  iframe HQ
  iunfold snapUB
  iexists γf, g, w0
  iframe Hpin HB0
  isplitr; · ipureintro; exact ⟨hg, hw0⟩
  iunfold snapHB
  iexists R', q'
  iframe HpR' Hq' Hss

end top

end Skel
end etcd_dist
end EtcdGrove
end Perennial
