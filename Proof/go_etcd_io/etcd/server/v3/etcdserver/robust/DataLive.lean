/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, liveinst T1, 2026-12-10; not for landing on its own).** A live install's backend open, on the
data store's side (`/shared/tmp/etcd-grove-d4/liveinst/T1-DESIGN.md`, "The updates"; ledger "2026-12-10 #92 liveinst:
D12′ per open"): `applySnapshot`'s `OpenSnapshotBackend` (server/etcdserver/server.go:1080 at the fork 94728676f) opens
the renamed image `is` once its rename is durable (the body at `live j true m`), in crash mode at the new open's names
`m` (the phase carries them, D-T1.2), and its commit point moves the body to `ropen γo m`; from there the restart's
path at `m` (`dataOpenDone_step` to `run true`).

The analogue of the restart's first-open glue (`DataRestartOpen.lean`'s `dataOpenGlueG`/`dataOpenUpd`/`dataOpen0`,
which take `run false` at `g.o` to `ropen γo g.o`), at `m`:

* `dataLQu0`/`dataLQc0`: the open's update output and closing frame, at the client's witness `dataROpenW … γo m`;
* `dataLiveOpenGlue`: the store's update `dataOpenUpdG` at the payload `dataKB m cl` (the body at `live j true m` lends
  the closed, settled image and the payload; the abort puts them back, the commit pins the record at `(is, D, γo, m)`
  and moves the body to `ropen γo m`);
* `dataLive_open`: `newFileM` at the mode `dataMdO m cl IC Out gic gout γo` from the client's side (its view at
  `(.live j true m, J, is)`), the payload's step and sync from the client's (`dataKBStep_holds m`), over the
  rep-independent part `DataFirstOpen.dataOpen0K`.

Defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRestartOpen
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataFirstOpen

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProofMode Fs backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section live
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- **The live open's update output** (`dataQu0` at the new open's names `m`): the client's witness of the open in
flight at `(.ropen γo m, J, is)`, and a quarter of the claim on `db` of `J`. -/
def dataLQu0 (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) (J is : Fs.Ino) (D : backend.Data)
    (γo : GName) (m : DataO) : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF :=
  fun _ => iprop(dataROpenW c cl g γt d J is D γo m ∗
    onFs iprop(∃ hh : Fs.NamesH, Fs.osNames J (.only [go!"db"]) (DFrac.own Qp.quarter) hh))

/-- **The live open's frame** (`dataQc0` at `m`): the witness and code's half of the claim back. -/
def dataLQc0 (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataN) (cl : DataCl GF) (g : DataG)
    (γt : GName) (d : DataAbs) (J is : Fs.Ino) (D : backend.Data) (γo : GName) (m : DataO) : IProp GF :=
  iprop(dataROpenW c cl g γt d J is D γo m ∗ onFs (nameAtFQJ (dataBkPath cfg) srvRowShare is J))

/-- **The rep glue of the live open** (`dataOpenGlueG` at `live j true m`): the store, the abstract state's half, the
birth, the client's view at `(.live j true m, J, is)`, the open's token and credits give the store's update at the
payload `dataKB m cl`: opened at `notCrashed`, the body (known to be at `live j true m`) joins its half of the claim with
code's quarter, lends the closed, settled image (`fileHoldsMDurS` as `openFileC`'s settled arm) and the payload
`dataKB m cl D D`; the abort closes it unchanged, the commit at `ropen γo m` with the record's pin registered
(`dataReg_add` on `g.γpr` at `(is, D, γo, m)`, a credit) and its token and two credits. -/
theorem dataLiveOpenGlue (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataN) (cl : DataCl GF)
    (g : DataG) (γt : GName) (d : DataAbs) (j : w64) (m : DataO) (J is : Fs.Ino) (D : backend.Data)
    (IC : backend.Data → backend.Data → IProp GF) (Out : backend.Data → IProp GF) (gic gout γo : GName)
    (hdb : d.db = some D) (hfs : ∃ cf, theFs GF = some cf) (Qu : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (hQu : ∀ x : Option (Nat × Nat × Fs.Ino) × Fs.Ino, x.2 = is → dataLQu0 c cl g γt d J is D γo m x ⊢ Qu x)
    (Pn : Fs.NamesH → IProp GF) :
    isDataStore c cl g γt ∗ ghostVar g.γa (1 : Qp).half d ∗ dataBorn c.γf ∗ dataView g (.live j true m, J, is) ∗
      token γo ∗ £ 3 ⊢
      dataOpenUpdG (dataBkPath cfg) J is D (dataKB m cl) (dataICw m IC) (dataOutw m Out) gic gout γo Qu Pn := by
  obtain ⟨cf, hcf0⟩ := hfs
  -- the program's instances are the ones in scope (`FsCtx` is a subsingleton)
  haveI hne : FsNoErrAll := by
    have hS : cf.S = (inferInstance : ExtSemantics fsExt) :=
      cf.has.sem_eq.symm.trans (inferInstance : HasExt fsExt).sem_eq
    have h1 := cf.ne
    rw [hS] at h1
    exact h1
  have h34 : ∀ hh : Fs.NamesH, Fs.osNames (L := hG.goose_localGS) J (.only [go!"db"]) (DFrac.own Qp.threeQuarters) hh ⊣⊢
      Fs.osNames (L := hG.goose_localGS) J (.only [go!"db"]) (DFrac.own (1 : Qp).half) hh ∗
        Fs.osNames (L := hG.goose_localGS) J (.only [go!"db"]) (DFrac.own Qp.quarter) hh := by
    intro hh
    rw [threeQuarters_half']
    exact Fs.osNames_frac (L := hG.goose_localGS) J (.only [go!"db"]) (1 : Qp).half Qp.quarter hh
  simp only [dataOpenUpdG, onFs_eq]
  iintro ⟨Hs, Ha, Hb, Hvw, Ht, Hlc⟩ %h %P %W %Pk %hi - Hq
  iapply Fs.osAUnc_coiter _ _ _ iprop(isDataStore c cl g γt ∗ ghostVar g.γa (1 : Qp).half d ∗ dataBorn c.γf ∗
      dataView g (.live j true m, J, is) ∗ token γo ∗ £ 3 ∗
      Fs.osNames J (.only [go!"db"]) (DFrac.own Qp.quarter) h) _ $$ [] [$Hs $Ha $Hb $Hvw $Ht $Hlc $Hq]
  iintro !> ⟨#Hs, Ha, #Hb, Hvw, Ht, Hlc, Hq⟩
  unfold Fs.osAUncPre
  iintro Hnc
  iunfold isDataStore at Hs
  icases Hs with ⟨#Hinv, #HH⟩
  imod inv_acc (E := ((((⊤ : CoPset) \ ↑(dbNs (dataBkPath cfg))) \ ↑Fs.osN) \ ↑Fs.osShN))
    (dataN_sub_openMask _) $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcr, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  iunfold dataRep at Hrep
  icases Hrep with ⟨%d', Hw, %ph, Hbody⟩
  icases ghostVar_agree g.γa _ _ _ _ $$ Ha Hw with %hd
  subst hd
  icases dataBody_view c cl g d ph $$ Hbody with ⟨%bv, %hph, Hbv, Hbk⟩
  icases dataView_agree g _ bv $$ Hvw Hbv with %hv
  subst hv
  ihave Hbody := Hbk $$ Hbv
  simp only at hph
  subst hph
  isimp only [dataBodyAt] at Hbody
  icases Hbody with ⟨%jd, %J', %i1, %Ds, %x, %htie, #Hborn, Hx, Hsp, Hdn, Hf, HK, Hγ, Hlv, Hsn⟩
  iunfold dataDbNameV at Hdn
  icases Hdn with ⟨Hdn, Hv⟩
  icases dataView_agree g _ _ $$ Hvw Hv with %hv2
  simp only [Prod.mk.injEq] at hv2
  obtain ⟨-, rfl, rfl⟩ := hv2
  obtain ⟨hdbs, hpn, hrd, hx, hlive⟩ := htie
  have hDl : Ds = D := by
    rw [hdb] at hdbs
    exact (Option.some.inj hdbs).symm
  subst hDl
  iunfold dataDbName at Hdn
  icases Hdn with ⟨%hfs', %h', Hn2, #Hcrn⟩
  icases Fs.osNames_agree J (.only [go!"db"]) _ _ h' h $$ Hn2 Hq with %hh
  subst hh
  ihave Hn := (h34 h').2 $$ [Hn2 Hq]
  · iframe Hn2 Hq
  imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ ((((⊤ : CoPset) \ ↑(dbNs (dataBkPath cfg))) \ ↑Fs.osN) \
    ↑Fs.osShN) \ ↑dataN from Std.LawfulSet.empty_subset)) with Hmcl
  imodintro
  isplitl [Hn Hf HK]
  · iframe Hn HK
    simp only [bbolt.openFileC, hi]
    iunfold bbolt.fileHoldsMDurCI
    ileft
    iapply bbolt.fileHoldsMDurS_C _ _ (dbLive_ne hlive) $$ Hf
  iframe Hnc
  isplit
  · -- abort: the body back at `live j true m`, unchanged
    iintro ⟨Hn, Hf, HK⟩
    ihave Hf : bbolt.fileHoldsMDurS is Ds $$ [Hf]
    · isimp only [bbolt.openFileC, hi] at Hf
      iunfold bbolt.fileHoldsMDurCI at Hf
      icases Hf with (Hf | ⟨%he, -⟩)
      · iapply bbolt.fileHoldsMDurC_S $$ Hf
      · iexfalso; ipureintro; exact dbLive_ne hlive he
    imod Hmcl with -
    icases (h34 h').1 $$ Hn with ⟨Hn2, Hq⟩
    imod Hclose $$ [Hw Hx Hsp Hn2 Hv Hf HK Hγ Hsn Hlv] with -
    · inext; ileft; iunfold dataRep; iexists d; iframe Hw; iexists (DataPh.live j true m)
      isimp only [dataBodyAt]
      iexists jd, J, is, Ds, x
      isplitr; · ipureintro; exact ⟨hdbs, hpn, hrd, hx, hlive⟩
      iframe Hborn Hx Hsp Hf HK Hγ Hlv Hsn
      iunfold dataDbNameV; iunfold dataDbName
      iframe Hv
      isplitr; · ipureintro; exact hfs'
      iexists h'; iframe Hn2 Hcrn
    imodintro
    try dsimp only
    iframe Ha Hvw Ht Hlc Hq Hb
    iunfold isDataStore
    iframe Hinv HH
  · -- commit: the record pinned at `(is, Ds, γo, m)`, the body at `ropen γo m`
    iintro %xx
    rcases xx with ⟨_ | ⟨y, s, ii⟩, i'⟩
    · simp only [crOut]
      iintro ⟨%hcr, #Hrec, Hn⟩
      have hx' : i' = is := by
        simp only [crIno] at hcr
        rw [hi] at hcr
        injection hcr with hcr
        injection hcr with hcr
        exact hcr.symm
      subst i'
      imod Hmcl with -
      icases Hlc with ⟨Hl1, Hl2, Hl3⟩
      ihave #Hreg : inv dataHN (dataHB c cl g) $$ [HH]
      · iunfold dataH at HH; icases HH with ⟨-, Hr⟩; iexact Hr
      imod inv_acc (E := (((((⊤ : CoPset) \ ↑(dbNs (dataBkPath cfg))) \ ↑Fs.osN) \ ↑Fs.osShN) \ ↑dataN))
        (dataHN_sub_openMask _) $$ Hreg with ⟨Hrb, Hclose2⟩
      imod lc_fupd_elim_later $$ Hl1 Hrb with Hrb
      iunfold dataHB at Hrb
      icases Hrb with ⟨Hps, Hpr, Hpk⟩
      imod dataReg_add g.γpr (recHandle c cl g) (is, Ds, γo, m) $$ [Hpr] with ⟨Hpr, #Hpin⟩
      · iframe Hpr
        iunfold recHandle
        iexists dataKB m cl, dataICw m IC, dataOutw m Out, gic, gout, P, W, Pk
        isplitr; · ipureintro; exact rfl
        iexact Hrec
      imod Hclose2 $$ [Hps Hpr Hpk] with -
      · inext; iunfold dataHB; iframe Hps Hpr Hpk
      imod dataView_update g _ _ (DataPh.ropen γo m, J, is) $$ Hvw Hv with ⟨Hvw, Hv⟩
      icases (h34 h').1 $$ Hn with ⟨Hn2, Hq⟩
      imod Hclose $$ [Hw Hx Hsp Hn2 Hv Ht Hl2 Hl3 Hγ Hsn Hlv] with -
      · inext; ileft; iunfold dataRep; iexists d; iframe Hw; iexists (DataPh.ropen γo m)
        isimp only [dataBodyAt]
        iexists jd, J, is, Ds, Ds, x
        isplitr; · ipureintro; exact ⟨⟨hdbs, .inl ⟨hpn, rfl⟩⟩, hrd, hx, hx, hlive, hlive⟩
        iframe Hborn Hx Hsp Hγ Hsn Hlv
        isplitl [Hn2 Hv]
        · iunfold dataDbNameV; iunfold dataDbName
          iframe Hv
          isplitr; · ipureintro; exact hfs'
          iexists h'; iframe Hn2 Hcrn
        iunfold dataBkROpen
        iexists Ds
        iframe Hpin Ht Hl2 Hl3
      imodintro
      iapply hQu (none, is) rfl
      iunfold dataLQu0
      isimp only [onFs_eq]
      isplitl [Ha Hvw]
      · iunfold dataROpenW
        iunfold isDataStore
        iframe Hinv HH Hb Ha Hvw Hpin
        ipureintro; exact Or.inl hpn
      iexists h'
      iexact Hq
    · simp only [crOut]
      iintro ⟨-, -, %hc, -⟩
      exact absurd (hi.symm.trans hc.1) (Option.some_ne_none _)

/-- (liveinst T1, D-T1.2) **The live install's backend open** (`live j true m` → `ropen γo m`; `dataOpen0`'s analogue at
the new open's names `m`): the client's side at the live install (the store, the abstract state's half at `d` with
`d.db = some D`, the birth, its view at `(.live j true m, J, is)`, code's half of the claim on `db` naming `is`), the
open's token and credits, the client's step and sync laws over `cl.KBc` (lifted to `dataKB m cl` by
`dataKBStep_holds`) and the saved certificate and output at the retirable `dataICw m IC`/`dataOutw m Out` give
`newFileM` at the mode `dataMdO m cl IC Out gic gout γo`: its update output is the witness of the open in flight at
`(is, D, γo, m)` (`dataLQu0`), its frame the witness and the claim back (`dataLQc0`). -/
theorem dataLive_open (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataN) (cl : DataCl GF)
    (g : DataG) (γt : GName) (d : DataAbs) (j : w64) (m : DataO) (J is : Fs.Ino) (D : backend.Data)
    (IC : backend.Data → backend.Data → IProp GF) (Out : backend.Data → IProp GF) (gic gout γo : GName)
    (dsn : GoString) (hnf : cfg.UnsafeNoFsync' = false) (hdst : dataBkPath cfg = child dsn go!"db")
    (hdb : d.db = some D) :
    isDataStore c cl g γt ∗ ghostVar g.γa (1 : Qp).half d ∗ dataBorn c.γf ∗
      onFs (nameAtFQJ (dataBkPath cfg) srvRowShare is J) ∗ dataView g (.live j true m, J, is) ∗
      token γo ∗ £ 3 ∗ kbStepI cl.KBc IC ∗ kbSyncI cl.KBc Out ∗
      savedPredOwn gic DFrac.discard (fun p : backend.Data × backend.Data => dataICw m IC p.1 p.2) ∗
      savedPredOwn gout DFrac.discard (dataOutw m Out) ⊢
    ∀ (P : BParams) (W Pk : BNames → IProp GF),
      newFileM (dataBkPath cfg) cfg.UnsafeNoFsync' D (dataLQu0 c cl g γt d J is D γo m)
        (fun x => iprop(⌜x.2 = is⌝ ∗ dataLQc0 cfg c cl g γt d J is D γo m)) P W Pk
        (dataMdO m cl IC Out gic gout γo) := by
  iintro ⟨Hs, Ha, Hb, Hn, Hvw, Ht, Hlc, Hst, Hsy, Hsv, Hso⟩
  ihave ⟨Hst, Hsy⟩ := dataKBStep_holds m cl IC Out $$ [Hst Hsy]
  · iframe Hst Hsy
  rcases hfs : theFs GF with _ | cf
  · iintro %P %W %Pk
    isimp only [nameAtFQJ, onFs_none hfs] at Hn
    iexfalso; iexact Hn
  ihave Hupd := dataLiveOpenGlue cfg c cl g γt d j m J is D IC Out gic gout γo hdb ⟨cf, hfs⟩ _ (fun _ _ => .rfl)
    (fun _ => iprop(True)) $$ [Hs Ha Hb Hvw Ht Hlc]
  · iframe Hs Ha Hb Hvw Ht Hlc
  unfold dataMdO
  iapply dataOpen0K cfg J is D (dataKB m cl) (fun Dl Dc => dataKB_timeless m cl Dl Dc) (dataICw m IC) (dataOutw m Out)
    gic gout γo dsn hnf hdst (dataROpenW c cl g γt d J is D γo m) _ _
    (fun _ _ => by unfold dataLQu0; exact .rfl)
    (fun x hx => by
      unfold dataLQc0
      iintro ⟨HW, Hn⟩
      iframe HW Hn
      ipureintro; exact hx) (fun _ => iprop(True))
  iframe Hst Hsy Hsv Hso
  isplitl [Hn]
  · simp only [onFs_some hfs, nameAtFQJ]
    icases Hn with ⟨%R, %dr, %b, %dq, %qc, %h, %hp, #Hinv, #Hsh, Hp, Hc, Hn⟩
    iexists R, dr, b, dq, qc, h
    iframe Hinv Hsh Hp Hc Hn
    isplitr
    · ipureintro; exact hp
    imodintro; itrivial
  iexact Hupd

/-! ## The live take, the live rename and its durability (T1-TAKE-DESIGN §8) -/

private theorem snapDirN_sub_noDataL : (↑snapDirN : CoPset) ⊆ (⊤ : CoPset) \ ↑dataN := by
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => dataN_snapDirN q ⟨hn, hq⟩⟩

private theorem osShN_sub_noDataL : (↑osShN : CoPset) ⊆ (⊤ : CoPset) \ ↑dataN := by
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => dataN_osShN q ⟨hn, hq⟩⟩

private theorem dataN_sub_osAuMaskL : (↑dataN : CoPset) ⊆ Fs.osAuMask := by
  have h1 := dataN_osN
  have h2 := dataN_osShN
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2
    ⟨CoPset.mem_full, fun hn => h1 q ⟨hq, hn⟩⟩, fun hn => h2 q ⟨hq, hn⟩⟩

private theorem fsNoErrOfL {cf : FsCtx GF} (_hcf : theFs GF = some cf) : FsNoErrAll := by
  have hS : cf.S = (inferInstance : ExtSemantics fsExt) :=
    cf.has.sem_eq.symm.trans (inferInstance : HasExt fsExt).sem_eq
  have h1 := cf.ne
  rw [hS] at h1
  exact h1

private theorem dataSnapsB_snapsL (c : DataN) (g : DataG) (d1 d2 : DataAbs) (h : d1.snaps = d2.snaps) :
    dataSnapsB (GF := GF) c g true d1 = dataSnapsB c g true d2 := by
  unfold dataSnapsB; rw [h]

/-- (liveinst T1, T1-TAKE-DESIGN §8) **The live take inside the data store, lent** (`dataSnapTake`'s proof with the
live mark in place of the revival's): a saved image at `j` above code's ceiling `x0` taken from the store's own
snapshot directory, lent: code gets half of the name's claim with the file's inode only (`snapHeldQ … ½ js (· = i)
True`) and the live install's ticket (its half of the take token at `(none, x0, some j)`, `dataTakeLive`), the store's
floor keeps the rest (`dataFloorT`'s live disjunct: the floor's half of the token, the registry with `j` in flight,
the lend record `dataLend`, `dataFloorT_liveLend`). The take refutes an earlier removal of `j` as the revival's does
(the counter at most `x0 + 1 ≤ j`; a revival mark disagrees with code's free half; an earlier live mark has the counter
past it, `dataLiveReg_mark`), and mints the live mark (`dataLiveReg_insert`), the removal fact `dataRmG c g j`'s third
disjunct. Also out: the store's roots fragment and their well-formedness (persistent), which `dataLive_ren` takes to
place the lend's directory at the store's `member/snap` (`lendRoots_js_eq`; inside the rename's update no invariant
on `osShN` can be opened). -/
theorem dataLiveTake (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (j : w64) (x0 : Nat)
    (hj : x0 < uint.nat j) :
    ⊢ £ 1 -∗ isDataStore c cl g γt -∗ dataBorn c.γf -∗ walBornG g.γbn -∗
      snapDirInvB (config.snapDirOf c.dd) c.γd (dataImgG c cl g) (dataRmG c g) -∗ snapSaved c.γd j -∗
      dataTakeFree g x0 -∗
      |NC={⊤}=> ∃ (Dj : backend.Data) (js i : Ino), dataTakeLive g x0 j ∗ dataLMark g j ∗
        storage.snapHeldQ (snap.snapDBPath (config.snapDirOf c.dd) j) (1 : Qp).half js (fun i' => iprop(⌜i' = i⌝))
          iprop(True) ∗ □ dataImgG c cl g j Dj ∗ osRoots (L := hG.goose_localGS) c.R ∗ ⌜RootsOk c.R⌝ := by
  iintro Hlc2 #Hst #Hbo #Hbn #Hsb #Hsv Htf Hnc
  iunfold isDataStore at Hst
  icases Hst with ⟨#Hinv, #HH⟩
  imod inv_acc CoPset.subseteq_top $$ Hinv with ⟨Hi, Hclose⟩
  icases Hi with >Hi
  icases Hi with (Hrep | ⟨Hc, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hc
  iunfold dataRep at Hrep
  icases Hrep with ⟨%d, Ha, %ph, Hb⟩
  icases dataBody_floor c cl g d ph x0 $$ [Hb Htf] with ⟨⟨%x, %Rc, Hx, Hback⟩, Htf⟩
  · isplitr [Hb Htf]; · iexact Hbo
    isplitl [Hb]; · iexact Hb
    iexact Htf
  icases dataFloorT_open c cl g x x0 Rc $$ [Hx Htf] with ⟨Hix, %hx, ⟨%n, Hn, %hn, Hreg⟩, Ht1, Ht2⟩
  · iframe Hx Htf
  -- the take, its update minting the live mark and moving the token to the live take in flight
  imod snapDir_takeQ_mask ((⊤ : CoPset) \ ↑dataN) snapDirN_sub_noDataL (config.snapDirOf c.dd) c.γd
      (dataImgG c cl g) (dataRmG c g) j
      iprop(monoNatAuthOwn c.γrm 1 n ∗ dataLiveReg g n none ∗ dataTakeFree g x0 ∗ dataTakeFree g x0)
      iprop(True) iprop(monoNatAuthOwn c.γrm 1 n ∗ dataLiveReg g n (some j) ∗ dataTakeLive g x0 j ∗
        dataTakeLive g x0 j ∗ dataLMark g j)
      $$ Hlc2 Hsb Hsv [Hn Hreg Ht1 Ht2] [] [] Hnc with ⟨Hnc, ⟨Hn, Hreg, Ht1, Ht2, #Hlm⟩, %Dj, Hheld, #Himg⟩
  · iframe Hn Hreg Ht1 Ht2
  · iintro ⟨Hn, Hreg, Ht1, -⟩ Hrm
    iunfold dataRmG at Hrm
    icases Hrm with ⟨-, (Hrm | ⟨%Js, Hm⟩ | #Hl)⟩
    rotate_right
    · -- an earlier live take's mark at `j`: the registry has the counter past it, above the floor's bound
      icases dataLiveReg_mark g n none j $$ [Hreg Hl] with ⟨-, %hr⟩
      · isplitl [Hreg]
        · iexact Hreg
        · iexact Hl
      rcases hr with hr | hr
      · cases hr
      · exfalso; omega
    · icases monoNatLbOwn_valid c.γrm 1 n (uint.nat j + 1) $$ Hn Hrm with %hv
      exfalso; omega
    · iunfold dataTakeMark at Hm
      icases Hm with ⟨%x1, Hm⟩
      iunfold dataTakeFree at Ht1
      icases dghostVar_agree g.γtk _ _ _ _ $$ Hm Ht1 with %hag
      simp at hag
  · iintro ⟨Hn, Hreg, Ht1, Ht2⟩
    imod dataLiveReg_insert g n j (by omega) $$ Hreg with ⟨Hreg, #Hlm⟩
    iunfold dataTakeFree at Ht1 Ht2
    imod dghostVar_update_halves ((none, x0, some j) : DataTk) g.γtk _ _ $$ Ht1 Ht2 with ⟨Ht1, Ht2⟩
    imodintro
    isplitr; · itrivial
    iframe Hn Hreg Hlm
    isplitl [Ht1 Ht2]; · iunfold dataTakeLive; iframe Ht1 Ht2
    iintro !>
    iunfold dataRmG
    iframe Hbn
    iright; iright; iexact Hlm
  -- the token lent: code's half, the store's record
  imod storage.snapHeld_lend _ _ _ $$ Hheld with ⟨%js, %i, Hcode, Hrec⟩
  rcases hfs : theFs GF with _ | cf
  · isimp only [onFs_none hfs] at Hrec
    iexfalso; iexact Hrec
  haveI hne : FsNoErrAll := fsNoErrOfL hfs
  isimp only [onFs_eq] at Hrec
  icases Hrec with ⟨%R, %dr, %b, %h, %hp, #Hsi, #Hp, Hnm, #Hnc0, Hf⟩
  obtain ⟨hpd, hb, hhb⟩ := hp
  rw [bootSnap.snapDBPath_child] at hpd
  obtain ⟨rfl, rfl⟩ := snapCrash.child_inj hb (snap.snapDBName_nameOk j) hpd.symm
  -- the record's roots are the store's (A4)
  iunfold dataH at HH
  icases HH with ⟨#Hsc, -⟩
  imod osSharedInv_roots R ((⊤ : CoPset) \ ↑dataN) osShN_sub_noDataL $$ Hsi with #Hr
  imod osSharedInv_roots c.R ((⊤ : CoPset) \ ↑dataN) osShN_sub_noDataL $$ Hsc with #Hrc
  icases osRoots_agree R c.R $$ Hr Hrc with %hR
  subst hR
  imod osSharedInv_rootsOk c.R osShN_sub_noDataL $$ Hsc with %hRok
  -- the record, the floor closed lent to the live take
  ihave Hl : iprop(dataLend c cl g j js) $$ [Hnm Hf]
  · iunfold dataLend
    isplitr; · ipureintro; exact ⟨_, hfs⟩
    iexists snap.snapDBName j, h, i, Dj
    isplitr; · ipureintro; exact ⟨bootSnap.snapDBPath_child _ _, hb, hhb⟩
    iframe Hp Hnm Hnc0 Hf Himg
  ihave Hx := dataFloorT_liveLend c cl g x n x0 Rc j js hn hx hj $$ [Hix Hn Ht2 Hreg Hl]
  · iframe Hix Hn Ht2 Hreg Hl
  imod Hclose $$ [Ha Hx Hback] with -
  · inext
    ileft
    iunfold dataRep
    iexists d
    iframe Ha
    iexists ph
    iapply Hback $$ Hx
  imodintro
  iframe Hnc
  iexists Dj, js, i
  iframe Ht1 Hlm Hcode Himg Hrc
  ipureintro; exact hRok

/-- (liveinst T1) **The live rename's output** (`renStep`'s `Qr`): the store, the abstract state at the rename in flight
(`dataRenPend d Ds`: the body at `live j false m`, the renamed file `is`), the image's registry fragment, the live
install's ticket back, and the view at `(.live j false m, J, is)` at the new open's names `m` the rename allocated. -/
def dataLQr (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) (J : Fs.Ino) (j : w64)
    (Ds : backend.Data) (x0 : Nat) (is : Fs.Ino) : IProp GF :=
  iprop(isDataStore c cl g γt ∗ dataBorn c.γf ∗ ghostVar g.γa (1 : Qp).half (dataRenPend d Ds) ∗
    dataRegAt c j Ds ∗ dataTakeLive g x0 j ∗ ∃ m : DataO, dataView g (.live j false m, J, is))

/-- (liveinst T1, D-T1.5) **The new open's names, allocated** at the image `Ds`: `γdb` whole at `(Ds, Ds)` with the
client's payload `cl.KBc Ds Ds` and the tie at `(x, Ds)` (`dataKB_intro`), the body's half of `γdt` at `(x, Ds)`, and
the open live (`γrt` at `false`, own 1). -/
theorem dataLive_allocO (cl : DataCl GF) (x : Nat) (Ds : backend.Data) (hx : x ≤ cl.idx Ds) :
    cl.KBc Ds Ds ⊢ |==> ∃ m : DataO, dataKB m cl Ds Ds ∗ ghostVar m.γdt (1 : Qp).half (x, Ds) ∗ dataLive m := by
  iintro HK
  imod ghostVar_alloc (GF := GF) ((Ds, Ds) : backend.Data × backend.Data) with ⟨%γdb', Hdb⟩
  imod ghostVar_alloc (GF := GF) ((x, Ds) : Nat × backend.Data) with ⟨%γdt', Hdt⟩
  imod dghostVar_alloc (GF := GF) false with ⟨%γrt', Hrt⟩
  icases ghostVar_split_half γdt' (1 : Qp) ((x, Ds) : Nat × backend.Data) $$ Hdt with ⟨Hd1, Hd2⟩
  imodintro
  iexists (⟨γdb', γdt', γrt'⟩ : DataO)
  isplitl [Hdb HK Hd2]
  · iapply dataKB_intro (⟨γdb', γdt', γrt'⟩ : DataO) cl x Ds hx
    isplitl [Hdb]; · iexact Hdb
    isplitl [HK]; · iexact HK
    iexact Hd2
  isplitl [Hd1]; · iexact Hd1
  iunfold dataLive; iexact Hrt

/-- (liveinst T1, D-T1.2/D-T1.5, T1-TAKE-DESIGN §8) **The live install's rename, over the store** (`run true → live j
false m`; `dataRen_stepL`'s analogue at the live take): the `renStep` code passes `OpenSnapshotBackend` at the rename of
`<j>.snap.db` onto `db` (`applySnapshot`, server.go:1080 at the fork 94728676f), with the body's half of `db`'s claim
(`s2 := some srvRowShare`) and the lend's half of the source's (`s1 := some ½`). The client holds the store at `run
true` (its view at `(.run true, J, i0)`, the abstract state's half at `d`), the live install's ticket
(`dataLiveTake`'s `dataTakeLive g x0 j`), the client's payload at the image (`cl.KBc Ds Ds`, D-T1.5: built by the
caller), the image's registry fragment, and the store's roots fragment (`dataLiveTake`'s). The opening opens the store
at `run true`, the floor with the ticket (`dataFloorT_liveOpen`: lent to that take), places the lend's directory at the
store's `member/snap` (`lendRoots_js_eq`) and joins the two halves of each claim. The old open is not touched: it keeps
running. An abort, or a commit with no effect, puts the lend back (`dataFloorT_liveLend`; with no effect code's ticket
is dropped, as Go panics on `OpenSnapshotBackend`'s error). A rename mints `db`'s old-or-new promise, allocates the new
open's names `m` with the payload `dataKB m cl Ds Ds` at the floor `j` (`dataLive_allocO`), moves the lend record into
the rename's committed record (`dataRenRec`, in the arm's `dataFloorLR`), the abstract state to the rename in flight
(`dataRenPend d Ds`) and the body to `live j false m`; code gets `dataLQr`. -/
theorem dataLive_ren (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataN) (cl : DataCl GF) (g : DataG)
    (γt : GName) (d : DataAbs) (J i0 : Fs.Ino) (γd : DBNames) (j : w64) (Ds : backend.Data) (x0 : Nat)
    (dsn : GoString) (F : Fs.Ino → IProp GF)
    (hdst : dataBkPath cfg = child dsn go!"db") (hDs : dbLive Ds) (hjD : uint.nat j ≤ cl.idx Ds)
    (hRok : RootsOk c.R) :
    isDataStore c cl g γt ∗ dataBorn c.γf ∗ ghostVar g.γa (1 : Qp).half d ∗ dataView g (.run true, J, i0) ∗
      dataTakeLive g x0 j ∗ cl.KBc Ds Ds ∗ dataRegAt c j Ds ∗ osRoots (L := hG.goose_localGS) c.R ⊢
    renStep (snap.snapDBPath (config.snapDirOf c.dd) j) (dataBkPath cfg) γd (some (1 : Qp).half)
      (some srvRowShare) J F (dataLQr c cl g γt d J j Ds x0) := by
  rcases hfs : theFs GF with _ | cf
  · iintro -
    unfold renStep
    ileft; ipureintro; exact hfs
  haveI hne : FsNoErrAll := fsNoErrOfL hfs
  have hfs' : ∃ c, theFs GF = some c := ⟨_, hfs⟩
  have hdbn : NameOk go!"db" := by unfold NameOk; decide
  have hcs' : ∀ x ∈ [go!"member", go!"snap"], NameOk x := by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl <;> decide
  unfold renStep
  simp only [onFs_eq, fracPlus, srvRowShare]
  iintro ⟨#Hs, #Hborn, Ha, Hv, Htk, HKs, #Hreg, #Hrc⟩
  iright
  iintro %R %dd %bs %bt %is %i0' %h %h' %l1 %l2 %hp #_ H1 H2 -
  obtain ⟨hsrc', hdst', hbs, hbt, hcs, -⟩ := hp
  have hbdb : bt = go!"db" := by
    have h1 := congrArg baseOf (hdst'.symm.trans hdst)
    rwa [Fs.baseOf_child' _ _ hbt, Fs.baseOf_child' _ _ hdbn] at h1
  subst hbdb
  iapply Fs.osAUnc_coiter _ _ _ iprop((Fs.osNames J (.only [bs]) (DFrac.own l1) h ∗
      Fs.osNames J (.only [go!"db"]) (DFrac.own l2) h') ∗
      ghostVar g.γa (1 : Qp).half d ∗ dataView g (.run true, J, i0) ∗ dataTakeLive g x0 j ∗ cl.KBc Ds Ds)
    $$ [] [$H1 $H2 $Ha $Hv $Htk $HKs]
  iintro !> ⟨⟨H1, H2⟩, Ha, Hv, Htk, HKs⟩
  unfold Fs.osAUncPre
  iintro Hnc
  iunfold isDataStore at Hs
  icases Hs with ⟨#Hinv, #HH⟩
  imod inv_acc dataN_sub_osAuMaskL $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcrd, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcrd
  iunfold dataRep at Hrep
  icases Hrep with ⟨%d', Hw, %ph, Hbody⟩
  icases ghostVar_agree g.γa _ _ _ _ $$ Ha Hw with %hd
  subst hd
  icases dataBody_view c cl g _ ph $$ Hbody with ⟨%bv, %hph, Hbv, Hbk⟩
  icases dataView_agree g _ bv $$ Hv Hbv with %hv
  subst hv
  ihave Hbody := Hbk $$ Hbv
  simp only at hph
  subst hph
  isimp only [dataBodyAt] at Hbody
  icases Hbody with ⟨%jd, %J', %i1, %Dl, %Dc, %x, %no, %htie, #Hborn', Hx, #Hsp, Hdn, Hbk, Hγ, Hsn, Hlv⟩
  iunfold dataDbNameV at Hdn
  icases Hdn with ⟨Hdn, Hv2⟩
  icases dataView_agree g _ _ $$ Hv Hv2 with %hv2
  simp only [Prod.mk.injEq] at hv2
  obtain ⟨-, rfl, rfl⟩ := hv2
  obtain ⟨htd, hR, hx1, hx2, hl1, hl2⟩ := htie
  -- the floor lent to the live take (code's ticket agrees): its lend record, the source's half claim
  icases dataFloorT_liveOpen c cl g x x0 noRec j $$ [Hx Htk] with
    ⟨Hix, ⟨%n, %Js, Hn, %hn, Hfh, Hrg, Hl⟩, Htk⟩
  · iframe Hx Htk
  iunfold dataLend at Hl
  icases Hl with ⟨-, %b, %hb, %ib, %Dj, %hpb, #Hpth, Hsn1, #Hcb, Hfb, #Himg⟩
  -- the lend's directory is the store's `member/snap` (A4)
  have hsdj := snapDirOf_joinPath_root hRok hR
  ihave #Hp' : iprop(osPathS c.R (joinPath c.dd [go!"member", go!"snap"]) DFrac.discard Js) $$ []
  · rw [← hsdj]; iexact Hpth
  ihave %hjs := lendRoots_js_eq c.R c.R c.dd [go!"member", go!"snap"] DFrac.discard jd Js J hRok hR hcs'
    $$ Hrc Hp' Hrc Hsp
  subst Js
  have hbb : bs = b := by
    have h1 := congrArg baseOf (hsrc'.symm.trans hpb.1)
    rwa [Fs.baseOf_child' _ _ hbs, Fs.baseOf_child' _ _ hpb.2.1] at h1
  subst b
  icases Fs.osNames_agree J (.only [bs]) _ _ hb h $$ Hsn1 H1 with %hhb
  subst hb
  have hib : ib = is := by
    have h2 := hpb.2.2.symm.trans hcs
    simp only [Option.some.injEq, Fs.Node.file.injEq] at h2
    exact h2
  subst ib
  ihave #Hrj : iprop(ghostMapElem c.γs j DFrac.discard Dj) $$ []
  · iunfold dataImgG at Himg; icases Himg with ⟨-, Hi⟩; iunfold dataImg at Hi; icases Hi with ⟨Hr, -⟩; iexact Hr
  ihave #Hreg2 : iprop(ghostMapElem c.γs j DFrac.discard Ds) $$ []
  · iunfold dataRegAt at Hreg; iexact Hreg
  icases ghostMapElem_agree j c.γs _ _ Dj Ds $$ Hrj Hreg2 with %hDjs
  subst Dj
  ihave H1 := (Fs.osNames_frac J (.only [bs]) l1 (1 : Qp).half h).2 $$ [H1 Hsn1]
  · iframe H1 Hsn1
  -- the body's half of `db`'s claim joins code's lent fraction
  iunfold dataDbName at Hdn
  icases Hdn with ⟨%hfs'', %h0, Hn0, #Hc0⟩
  icases Fs.osNames_agree J (.only [go!"db"]) _ _ h0 h' $$ Hn0 H2 with %hh
  subst hh
  ihave H2 := (Fs.osNames_frac J (.only [go!"db"]) l2 (1 : Qp).half h0).2 $$ [H2 Hn0]
  · iframe H2 Hn0
  imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ Fs.osAuMask \ ↑dataN from Std.LawfulSet.empty_subset)) with Hmcl
  imodintro
  isplitl [H1 H2]
  · iframe H1 H2
  iframe Hnc
  isplit
  · -- abort: the lend record back, the store unchanged
    iintro ⟨H1, H2⟩
    imod Hmcl with -
    icases (Fs.osNames_frac J (.only [go!"db"]) l2 (1 : Qp).half h0).1 $$ H2 with ⟨H2, Hn0⟩
    icases (Fs.osNames_frac J (.only [bs]) l1 (1 : Qp).half h).1 $$ H1 with ⟨H1, Hsn1⟩
    ihave Hx := dataFloorT_liveLend c cl g x n x0 noRec j J hn.1 hn.2.1 hn.2.2 $$ [Hix Hn Hfh Hrg Hsn1 Hfb]
    · iframe Hix Hn Hfh Hrg
      iunfold dataLend
      isplitr; · ipureintro; exact hfs'
      iexists bs, h, is, Ds
      iframe Hpth Hsn1 Hcb Hfb Himg
      ipureintro; exact hpb
    imod Hclose $$ [Hw Hx Hsp Hn0 Hv2 Hbk Hγ Hsn Hlv] with -
    · inext; ileft; iunfold dataRep; iexists d; iframe Hw; iexists (DataPh.run true)
      isimp only [dataBodyAt]
      iexists jd, J, i0, Dl, Dc, x, no
      isplitr; · ipureintro; exact ⟨htd, hR, hx1, hx2, hl1, hl2⟩
      iframe Hborn Hx Hsp Hbk Hγ Hsn Hlv
      iunfold dataDbNameV; iunfold dataDbName
      iframe Hv2
      isplitr; · ipureintro; exact hfs''
      iexists h0; iframe Hn0 Hc0
    imodintro
    try dsimp only
    iframe H1 H2 Ha Hv Htk HKs
  · -- commit
    iintro %o Hβ
    imod Hmcl with -
    rcases o with _ | ⟨x', s⟩
    · -- no effect: as the abort (code's ticket dropped)
      isimp only [renFileOut, Fs.logOut, Fs.claimOut] at Hβ
      isimp only [renFileOut, Fs.logOut, Fs.claimOut]
      icases Hβ with ⟨-, H1, H2⟩
      icases (Fs.osNames_frac J (.only [go!"db"]) l2 (1 : Qp).half h0).1 $$ H2 with ⟨H2, Hn0⟩
      icases (Fs.osNames_frac J (.only [bs]) l1 (1 : Qp).half h).1 $$ H1 with ⟨H1, Hsn1⟩
      ihave Hx := dataFloorT_liveLend c cl g x n x0 noRec j J hn.1 hn.2.1 hn.2.2 $$ [Hix Hn Hfh Hrg Hsn1 Hfb]
      · iframe Hix Hn Hfh Hrg
        iunfold dataLend
        isplitr; · ipureintro; exact hfs'
        iexists bs, h, is, Ds
        iframe Hpth Hsn1 Hcb Hfb Himg
        ipureintro; exact hpb
      imod Hclose $$ [Hw Hx Hsp Hn0 Hv2 Hbk Hγ Hsn Hlv] with -
      · inext; ileft; iunfold dataRep; iexists d; iframe Hw; iexists (DataPh.run true)
        isimp only [dataBodyAt]
        iexists jd, J, i0, Dl, Dc, x, no
        isplitr; · ipureintro; exact ⟨htd, hR, hx1, hx2, hl1, hl2⟩
        iframe Hborn Hx Hsp Hbk Hγ Hsn Hlv
        iunfold dataDbNameV; iunfold dataDbName
        iframe Hv2
        isplitr; · ipureintro; exact hfs''
        iexists h0; iframe Hn0 Hc0
      imodintro
      iframe H1 H2
      iintro %hs
      cases hs
    · -- renamed: the body to `live j false m`
      isimp only [renFileOut, Fs.logOut, Fs.claimOut] at Hβ
      isimp only [renFileOut, Fs.logOut, Fs.claimOut]
      icases Hβ with ⟨Hlog, H1, H2⟩
      icases (Fs.osNames_frac J (.only [go!"db"]) l2 (1 : Qp).half _).1 $$ H2 with ⟨H2, Hn0⟩
      icases (Fs.osNames_frac J (.only [bs]) l1 (1 : Qp).half _).1 $$ H1 with ⟨H1, Hsn1⟩
      have hws : (renFileEnt J bs J go!"db" is h0 s).op.Writes J bs := by
        unfold renFileEnt
        simp [Fs.MetaOp.Writes, Fs.MetaOp.slots]
      have hwd : (renFileEnt J bs J go!"db" is h0 s).op.Writes J go!"db" := by
        unfold renFileEnt
        exact Or.inl (by simp [Fs.MetaOp.slots])
      have hcd : (<[go!"db" := Fs.Node.file is]> h0.cur) !! go!"db" = some (Fs.Node.file is) :=
        GMap.lookup_insert _ _ _
      ihave #Hc1 := nameCrash_rename (hd := h0) (i0 := i0) (x := x') hwd hcd $$ Hc0
      ihave Hfs := bbolt.fileHoldsMDurS_C _ _ (dbLive_ne hDs) $$ Hfb
      -- (D-T1.5) the new open's names, its payload at the image from the client's `cl.KBc Ds Ds`
      imod dataLive_allocO cl (uint.nat j) Ds hjD $$ HKs with ⟨%m, HKm, Hdm, Hlm⟩
      imod ghostVar_update_halves (dataRenPend d Ds) g.γa _ _ $$ Ha Hw with ⟨Ha, Hw⟩
      imod dataView_update g _ _ (DataPh.live j false m, J, is) $$ Hv Hv2 with ⟨Hv, Hv2⟩
      -- the live rename committed: the lend record becomes the rename's record, in the arm's floor
      ihave Hx : iprop(dataFloorLR c cl g x j is Ds x' (renFileEnt J bs J go!"db" is h0 s)) $$
        [Hix Hn Hfh Hrg Hsn1]
      · iunfold dataFloorLR
        iframe Hix; iexists n, x0, J; iframe Hn
        isplitr; · ipureintro; exact hn
        isplitl [Hfh]; · iexact Hfh
        isplitl [Hrg]; · iexact Hrg
        iunfold dataRenRec
        isplitr; · ipureintro; exact hfs'
        isplitr; · ipureintro; exact ⟨rfl, hjD⟩
        iexists bs, h
        isplitr; · ipureintro; exact ⟨hpb.1, hpb.2.1, hpb.2.2, hws⟩
        iframe Hpth Hsn1 Hcb Himg
      imod Hclose $$ [Hw Hx Hsp Hn0 Hv2 Hbk Hγ Hlv Hfs HKm Hdm Hlm Hsn] with -
      · inext; ileft; iunfold dataRep; iexists (dataRenPend d Ds); iframe Hw
        iexists (DataPh.live j false m)
        isimp only [dataBodyAt]
        iexists jd, J, i0, is, Dl, Dc, Ds, x, uint.nat j, x', (renFileEnt J bs J go!"db" is h0 s), no
        isplitr
        · ipureintro
          exact ⟨by simp [dataRenPend, htd.1], by simp [dataRenPend], hR, hx1, hx2, hjD, hl1, hl2, hDs⟩
        iframe Hborn Hx Hsp
        isplitl [Hn0 Hv2]
        · iunfold dataLiveNameV; iunfold dataRenName
          iframe Hv2
          isplitr; · ipureintro; exact hfs''
          iexists _; iframe Hn0 Hc1
          iexists h0, _
          iframe Hc0
          ipureintro; exact ⟨rfl, hcd, hwd⟩
        isplitl [Hbk]
        · isimp only [dataBkRun, ↓reduceIte] at Hbk; iexact Hbk
        iframe Hγ Hlv Hfs HKm Hdm Hlm
        rw [dataSnapsB_snapsL c g (dataRenPend d Ds) d (by simp [dataRenPend])]
        iexact Hsn
      imodintro
      iframe Hlog H1 H2
      iintro -
      iunfold dataLQr
      iframe Hborn Ha Hreg Htk
      isplitr
      · iunfold isDataStore; iframe Hinv HH
      iexists m; iexact Hv

/-- (M6b-6, 2026-12-11) **The live rename's output at given names `m`** (`dataLQr` with the new open's names fixed
before the call, `dataLive_renM`). -/
def dataLQrM (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) (J : Fs.Ino) (j : w64)
    (Ds : backend.Data) (x0 : Nat) (m : DataO) (is : Fs.Ino) : IProp GF :=
  iprop(isDataStore c cl g γt ∗ dataBorn c.γf ∗ ghostVar g.γa (1 : Qp).half (dataRenPend d Ds) ∗
    dataRegAt c j Ds ∗ dataTakeLive g x0 j ∗ dataView g (.live j false m, J, is))

/-- (M6b-6, 2026-12-11) **`dataLive_ren` with the new open's names allocated before the call** (by
`dataLive_allocO cl j Ds hjD` at the image's `cl.KBc Ds Ds`, as `dataLive_ren` does at the rename): `OpenSnapshotBackend`'s
mode family `bm` is fixed before the call, and the live open's mode `dataMdO m …` names `m`. The rename's update takes
the new open's payload, its tie half and its liveness in place of `cl.KBc Ds Ds`; the rest is `dataLive_ren`'s. -/
theorem dataLive_renM (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataN) (cl : DataCl GF) (g : DataG)
    (γt : GName) (d : DataAbs) (J i0 : Fs.Ino) (γd : DBNames) (j : w64) (Ds : backend.Data) (x0 : Nat)
    (dsn : GoString) (F : Fs.Ino → IProp GF) (m : DataO)
    (hdst : dataBkPath cfg = child dsn go!"db") (hDs : dbLive Ds) (hjD : uint.nat j ≤ cl.idx Ds)
    (hRok : RootsOk c.R) :
    isDataStore c cl g γt ∗ dataBorn c.γf ∗ ghostVar g.γa (1 : Qp).half d ∗ dataView g (.run true, J, i0) ∗
      dataTakeLive g x0 j ∗
      (dataKB m cl Ds Ds ∗ ghostVar m.γdt (1 : Qp).half (uint.nat j, Ds) ∗ dataLive m) ∗ dataRegAt c j Ds ∗ osRoots (L := hG.goose_localGS) c.R ⊢
    renStep (snap.snapDBPath (config.snapDirOf c.dd) j) (dataBkPath cfg) γd (some (1 : Qp).half)
      (some srvRowShare) J F (dataLQrM c cl g γt d J j Ds x0 m) := by
  rcases hfs : theFs GF with _ | cf
  · iintro -
    unfold renStep
    ileft; ipureintro; exact hfs
  haveI hne : FsNoErrAll := fsNoErrOfL hfs
  have hfs' : ∃ c, theFs GF = some c := ⟨_, hfs⟩
  have hdbn : NameOk go!"db" := by unfold NameOk; decide
  have hcs' : ∀ x ∈ [go!"member", go!"snap"], NameOk x := by
    intro x hx
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl <;> decide
  unfold renStep
  simp only [onFs_eq, fracPlus, srvRowShare]
  iintro ⟨#Hs, #Hborn, Ha, Hv, Htk, HKs, #Hreg, #Hrc⟩
  iright
  iintro %R %dd %bs %bt %is %i0' %h %h' %l1 %l2 %hp #_ H1 H2 -
  obtain ⟨hsrc', hdst', hbs, hbt, hcs, -⟩ := hp
  have hbdb : bt = go!"db" := by
    have h1 := congrArg baseOf (hdst'.symm.trans hdst)
    rwa [Fs.baseOf_child' _ _ hbt, Fs.baseOf_child' _ _ hdbn] at h1
  subst hbdb
  iapply Fs.osAUnc_coiter _ _ _ iprop((Fs.osNames J (.only [bs]) (DFrac.own l1) h ∗
      Fs.osNames J (.only [go!"db"]) (DFrac.own l2) h') ∗
      ghostVar g.γa (1 : Qp).half d ∗ dataView g (.run true, J, i0) ∗ dataTakeLive g x0 j ∗
      (dataKB m cl Ds Ds ∗ ghostVar m.γdt (1 : Qp).half (uint.nat j, Ds) ∗ dataLive m))
    $$ [] [$H1 $H2 $Ha $Hv $Htk $HKs]
  iintro !> ⟨⟨H1, H2⟩, Ha, Hv, Htk, HKs⟩
  unfold Fs.osAUncPre
  iintro Hnc
  iunfold isDataStore at Hs
  icases Hs with ⟨#Hinv, #HH⟩
  imod inv_acc dataN_sub_osAuMaskL $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcrd, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcrd
  iunfold dataRep at Hrep
  icases Hrep with ⟨%d', Hw, %ph, Hbody⟩
  icases ghostVar_agree g.γa _ _ _ _ $$ Ha Hw with %hd
  subst hd
  icases dataBody_view c cl g _ ph $$ Hbody with ⟨%bv, %hph, Hbv, Hbk⟩
  icases dataView_agree g _ bv $$ Hv Hbv with %hv
  subst hv
  ihave Hbody := Hbk $$ Hbv
  simp only at hph
  subst hph
  isimp only [dataBodyAt] at Hbody
  icases Hbody with ⟨%jd, %J', %i1, %Dl, %Dc, %x, %no, %htie, #Hborn', Hx, #Hsp, Hdn, Hbk, Hγ, Hsn, Hlv⟩
  iunfold dataDbNameV at Hdn
  icases Hdn with ⟨Hdn, Hv2⟩
  icases dataView_agree g _ _ $$ Hv Hv2 with %hv2
  simp only [Prod.mk.injEq] at hv2
  obtain ⟨-, rfl, rfl⟩ := hv2
  obtain ⟨htd, hR, hx1, hx2, hl1, hl2⟩ := htie
  -- the floor lent to the live take (code's ticket agrees): its lend record, the source's half claim
  icases dataFloorT_liveOpen c cl g x x0 noRec j $$ [Hx Htk] with
    ⟨Hix, ⟨%n, %Js, Hn, %hn, Hfh, Hrg, Hl⟩, Htk⟩
  · iframe Hx Htk
  iunfold dataLend at Hl
  icases Hl with ⟨-, %b, %hb, %ib, %Dj, %hpb, #Hpth, Hsn1, #Hcb, Hfb, #Himg⟩
  -- the lend's directory is the store's `member/snap` (A4)
  have hsdj := snapDirOf_joinPath_root hRok hR
  ihave #Hp' : iprop(osPathS c.R (joinPath c.dd [go!"member", go!"snap"]) DFrac.discard Js) $$ []
  · rw [← hsdj]; iexact Hpth
  ihave %hjs := lendRoots_js_eq c.R c.R c.dd [go!"member", go!"snap"] DFrac.discard jd Js J hRok hR hcs'
    $$ Hrc Hp' Hrc Hsp
  subst Js
  have hbb : bs = b := by
    have h1 := congrArg baseOf (hsrc'.symm.trans hpb.1)
    rwa [Fs.baseOf_child' _ _ hbs, Fs.baseOf_child' _ _ hpb.2.1] at h1
  subst b
  icases Fs.osNames_agree J (.only [bs]) _ _ hb h $$ Hsn1 H1 with %hhb
  subst hb
  have hib : ib = is := by
    have h2 := hpb.2.2.symm.trans hcs
    simp only [Option.some.injEq, Fs.Node.file.injEq] at h2
    exact h2
  subst ib
  ihave #Hrj : iprop(ghostMapElem c.γs j DFrac.discard Dj) $$ []
  · iunfold dataImgG at Himg; icases Himg with ⟨-, Hi⟩; iunfold dataImg at Hi; icases Hi with ⟨Hr, -⟩; iexact Hr
  ihave #Hreg2 : iprop(ghostMapElem c.γs j DFrac.discard Ds) $$ []
  · iunfold dataRegAt at Hreg; iexact Hreg
  icases ghostMapElem_agree j c.γs _ _ Dj Ds $$ Hrj Hreg2 with %hDjs
  subst Dj
  ihave H1 := (Fs.osNames_frac J (.only [bs]) l1 (1 : Qp).half h).2 $$ [H1 Hsn1]
  · iframe H1 Hsn1
  -- the body's half of `db`'s claim joins code's lent fraction
  iunfold dataDbName at Hdn
  icases Hdn with ⟨%hfs'', %h0, Hn0, #Hc0⟩
  icases Fs.osNames_agree J (.only [go!"db"]) _ _ h0 h' $$ Hn0 H2 with %hh
  subst hh
  ihave H2 := (Fs.osNames_frac J (.only [go!"db"]) l2 (1 : Qp).half h0).2 $$ [H2 Hn0]
  · iframe H2 Hn0
  imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ Fs.osAuMask \ ↑dataN from Std.LawfulSet.empty_subset)) with Hmcl
  imodintro
  isplitl [H1 H2]
  · iframe H1 H2
  iframe Hnc
  isplit
  · -- abort: the lend record back, the store unchanged
    iintro ⟨H1, H2⟩
    imod Hmcl with -
    icases (Fs.osNames_frac J (.only [go!"db"]) l2 (1 : Qp).half h0).1 $$ H2 with ⟨H2, Hn0⟩
    icases (Fs.osNames_frac J (.only [bs]) l1 (1 : Qp).half h).1 $$ H1 with ⟨H1, Hsn1⟩
    ihave Hx := dataFloorT_liveLend c cl g x n x0 noRec j J hn.1 hn.2.1 hn.2.2 $$ [Hix Hn Hfh Hrg Hsn1 Hfb]
    · iframe Hix Hn Hfh Hrg
      iunfold dataLend
      isplitr; · ipureintro; exact hfs'
      iexists bs, h, is, Ds
      iframe Hpth Hsn1 Hcb Hfb Himg
      ipureintro; exact hpb
    imod Hclose $$ [Hw Hx Hsp Hn0 Hv2 Hbk Hγ Hsn Hlv] with -
    · inext; ileft; iunfold dataRep; iexists d; iframe Hw; iexists (DataPh.run true)
      isimp only [dataBodyAt]
      iexists jd, J, i0, Dl, Dc, x, no
      isplitr; · ipureintro; exact ⟨htd, hR, hx1, hx2, hl1, hl2⟩
      iframe Hborn Hx Hsp Hbk Hγ Hsn Hlv
      iunfold dataDbNameV; iunfold dataDbName
      iframe Hv2
      isplitr; · ipureintro; exact hfs''
      iexists h0; iframe Hn0 Hc0
    imodintro
    try dsimp only
    iframe H1 H2 Ha Hv Htk HKs
  · -- commit
    iintro %o Hβ
    imod Hmcl with -
    rcases o with _ | ⟨x', s⟩
    · -- no effect: as the abort (code's ticket dropped)
      isimp only [renFileOut, Fs.logOut, Fs.claimOut] at Hβ
      isimp only [renFileOut, Fs.logOut, Fs.claimOut]
      icases Hβ with ⟨-, H1, H2⟩
      icases (Fs.osNames_frac J (.only [go!"db"]) l2 (1 : Qp).half h0).1 $$ H2 with ⟨H2, Hn0⟩
      icases (Fs.osNames_frac J (.only [bs]) l1 (1 : Qp).half h).1 $$ H1 with ⟨H1, Hsn1⟩
      ihave Hx := dataFloorT_liveLend c cl g x n x0 noRec j J hn.1 hn.2.1 hn.2.2 $$ [Hix Hn Hfh Hrg Hsn1 Hfb]
      · iframe Hix Hn Hfh Hrg
        iunfold dataLend
        isplitr; · ipureintro; exact hfs'
        iexists bs, h, is, Ds
        iframe Hpth Hsn1 Hcb Hfb Himg
        ipureintro; exact hpb
      imod Hclose $$ [Hw Hx Hsp Hn0 Hv2 Hbk Hγ Hsn Hlv] with -
      · inext; ileft; iunfold dataRep; iexists d; iframe Hw; iexists (DataPh.run true)
        isimp only [dataBodyAt]
        iexists jd, J, i0, Dl, Dc, x, no
        isplitr; · ipureintro; exact ⟨htd, hR, hx1, hx2, hl1, hl2⟩
        iframe Hborn Hx Hsp Hbk Hγ Hsn Hlv
        iunfold dataDbNameV; iunfold dataDbName
        iframe Hv2
        isplitr; · ipureintro; exact hfs''
        iexists h0; iframe Hn0 Hc0
      imodintro
      iframe H1 H2
      iintro %hs
      cases hs
    · -- renamed: the body to `live j false m`
      isimp only [renFileOut, Fs.logOut, Fs.claimOut] at Hβ
      isimp only [renFileOut, Fs.logOut, Fs.claimOut]
      icases Hβ with ⟨Hlog, H1, H2⟩
      icases (Fs.osNames_frac J (.only [go!"db"]) l2 (1 : Qp).half _).1 $$ H2 with ⟨H2, Hn0⟩
      icases (Fs.osNames_frac J (.only [bs]) l1 (1 : Qp).half _).1 $$ H1 with ⟨H1, Hsn1⟩
      have hws : (renFileEnt J bs J go!"db" is h0 s).op.Writes J bs := by
        unfold renFileEnt
        simp [Fs.MetaOp.Writes, Fs.MetaOp.slots]
      have hwd : (renFileEnt J bs J go!"db" is h0 s).op.Writes J go!"db" := by
        unfold renFileEnt
        exact Or.inl (by simp [Fs.MetaOp.slots])
      have hcd : (<[go!"db" := Fs.Node.file is]> h0.cur) !! go!"db" = some (Fs.Node.file is) :=
        GMap.lookup_insert _ _ _
      ihave #Hc1 := nameCrash_rename (hd := h0) (i0 := i0) (x := x') hwd hcd $$ Hc0
      ihave Hfs := bbolt.fileHoldsMDurS_C _ _ (dbLive_ne hDs) $$ Hfb
      -- (D-T1.5) the new open's names, its payload at the image from the client's `cl.KBc Ds Ds`
      icases HKs with ⟨HKm, Hdm, Hlm⟩
      imod ghostVar_update_halves (dataRenPend d Ds) g.γa _ _ $$ Ha Hw with ⟨Ha, Hw⟩
      imod dataView_update g _ _ (DataPh.live j false m, J, is) $$ Hv Hv2 with ⟨Hv, Hv2⟩
      -- the live rename committed: the lend record becomes the rename's record, in the arm's floor
      ihave Hx : iprop(dataFloorLR c cl g x j is Ds x' (renFileEnt J bs J go!"db" is h0 s)) $$
        [Hix Hn Hfh Hrg Hsn1]
      · iunfold dataFloorLR
        iframe Hix; iexists n, x0, J; iframe Hn
        isplitr; · ipureintro; exact hn
        isplitl [Hfh]; · iexact Hfh
        isplitl [Hrg]; · iexact Hrg
        iunfold dataRenRec
        isplitr; · ipureintro; exact hfs'
        isplitr; · ipureintro; exact ⟨rfl, hjD⟩
        iexists bs, h
        isplitr; · ipureintro; exact ⟨hpb.1, hpb.2.1, hpb.2.2, hws⟩
        iframe Hpth Hsn1 Hcb Himg
      imod Hclose $$ [Hw Hx Hsp Hn0 Hv2 Hbk Hγ Hlv Hfs HKm Hdm Hlm Hsn] with -
      · inext; ileft; iunfold dataRep; iexists (dataRenPend d Ds); iframe Hw
        iexists (DataPh.live j false m)
        isimp only [dataBodyAt]
        iexists jd, J, i0, is, Dl, Dc, Ds, x, uint.nat j, x', (renFileEnt J bs J go!"db" is h0 s), no
        isplitr
        · ipureintro
          exact ⟨by simp [dataRenPend, htd.1], by simp [dataRenPend], hR, hx1, hx2, hjD, hl1, hl2, hDs⟩
        iframe Hborn Hx Hsp
        isplitl [Hn0 Hv2]
        · iunfold dataLiveNameV; iunfold dataRenName
          iframe Hv2
          isplitr; · ipureintro; exact hfs''
          iexists _; iframe Hn0 Hc1
          iexists h0, _
          iframe Hc0
          ipureintro; exact ⟨rfl, hcd, hwd⟩
        isplitl [Hbk]
        · isimp only [dataBkRun, ↓reduceIte] at Hbk; iexact Hbk
        iframe Hγ Hlv Hfs HKm Hdm Hlm
        rw [dataSnapsB_snapsL c g (dataRenPend d Ds) d (by simp [dataRenPend])]
        iexact Hsn
      imodintro
      iframe Hlog H1 H2
      iintro -
      iunfold dataLQrM
      iframe Hborn Ha Hreg Htk
      isplitr
      · iunfold isDataStore; iframe Hinv HH
      iexact Hv

/-- (liveinst T1, D-T1.2/D-T1.3, T1-TAKE-DESIGN §8) **The live rename durable** (`live j false m → live j true m`, on
`renamedDur`; `dataRen_done`'s analogue): once the rename is durable (code's promise `durNamed is` on `db`'s history),
the store moves to `live j true m` at the recovered state `dataRecD d Ds`: the body's half of the claim takes code's
promise (the same history), the old open retires (`dataLive_retire n`: its `dataBkOpen` and `dataRetired n` go to code,
its half of `γdt` is dropped), the floor rises to `j` with the counter at `j + 1` (code gets its lower bound, M6b-6 item 3: `storage.Release`'s
removals below `j`, `dataRmG`'s first disjunct) and code's ticket comes back free at the ceiling `j`
(`dataFloorLR_dur`), the new payload's tie moves to the floor `j` (`dataKB_live m`, then
`dataKB_intro`), and the renamed file settles. -/
theorem dataLive_dur (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) (J is : Fs.Ino) (j : w64)
    (m : DataO) (Ds : backend.Data) (x0 : Nat) (q : Qp) (h : Fs.NamesH) (E : CoPset) (hE : (↑dataN : CoPset) ⊆ E) :
    ⊢ isDataStore c cl g γt -∗ ghostVar g.γa (1 : Qp).half (dataRenPend d Ds) -∗
      dataView g (.live j false m, J, is) -∗ dataTakeLive g x0 j -∗
      Fs.osNames J (.only [go!"db"]) (DFrac.own q) h -∗ nameCrash h J go!"db" (durNamed is) -∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ={E}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ ghostVar g.γa (1 : Qp).half (dataRecD d Ds) ∗
        dataView g (.live j true m, J, is) ∗ Fs.osNames J (.only [go!"db"]) (DFrac.own q) h ∗
        dataTakeFree g (uint.nat j) ∗ monoNatLbOwn c.γrm (uint.nat j + 1) ∗
        ∃ (i0 : Fs.Ino) (n : DataO), dataBkOpen g n i0 ∗ dataRetired n := by
  iintro #Hs Ha Hv Htk Hq #Hcr Hnc
  iunfold isDataStore at Hs
  icases Hs with ⟨#Hinv, #HH⟩
  imod inv_acc hE $$ Hinv with ⟨Hi, Hclose⟩
  imod Hi with (Hrep | ⟨#Hcrd, -⟩)
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcrd
  iunfold dataRep at Hrep
  icases Hrep with ⟨%d', Hw, %ph, Hbody⟩
  icases ghostVar_agree g.γa _ _ _ _ $$ Ha Hw with %hd
  subst hd
  icases dataBody_view c cl g _ ph $$ Hbody with ⟨%bv, %hph, Hbv, Hbk⟩
  icases dataView_agree g _ bv $$ Hv Hbv with %hv
  subst hv
  ihave Hbody := Hbk $$ Hbv
  simp only at hph
  subst hph
  isimp only [dataBodyAt] at Hbody
  icases Hbody with ⟨%jd, %J', %i0, %is', %Dl, %Dc, %Ds', %x, %xs, %xr, %er, %n, %hl, #Hborn, Hx, Hsp, Hrn,
    Hbo, -, Hlvn, Hfs, HK, Hγm, Hlvm, Hsn⟩
  iunfold dataLiveNameV at Hrn
  icases Hrn with ⟨Hrn, Hv2⟩
  icases dataView_agree g _ _ $$ Hv Hv2 with %hv2
  simp only [Prod.mk.injEq] at hv2
  obtain ⟨-, rfl, rfl⟩ := hv2
  obtain ⟨-, hps, hR, -, -, -, -, -, hl3⟩ := hl
  have hDs : Ds' = Ds := by
    simp only [dataRenPend] at hps
    exact (Option.some.inj hps).symm
  subst hDs
  iunfold dataRenName at Hrn
  icases Hrn with ⟨%hfs', %h0, Hn0, -⟩
  icases Fs.osNames_agree J (.only [go!"db"]) _ _ h0 h $$ Hn0 Hq with %hh
  subst hh
  imod ghostVar_update_halves (dataRecD d Ds') g.γa _ _ $$ Ha Hw with ⟨Ha, Hw⟩
  imod dataView_update g _ _ (DataPh.live j true m, J, is) $$ Hv Hv2 with ⟨Hv, Hv2⟩
  -- the floor to `j`, the counter to `j + 1`, code's ticket back free at `j`
  imod dataFloorLR_dur c cl g x j is Ds' xr er x0 $$ [Hx Htk] with ⟨%hjD, Hx, Htf, #Hrm⟩
  · iframe Hx Htk
  -- the new payload's tie at the floor `j`
  icases dataKB_live m cl Ds' Ds' $$ [$Hlvm $HK] with ⟨Hlvm, Hdb, HKc, HT⟩
  iunfold dataKBTie at HT
  icases HT with ⟨%w, Hdt2, -⟩
  icases ghostVar_agree m.γdt _ _ _ _ $$ Hγm Hdt2 with %hw
  subst hw
  ihave Hdt := (ghostVar_split_half m.γdt (1 : Qp) (xs, Ds')).2 $$ [Hγm Hdt2]
  · iframe Hγm Hdt2
  imod ghostVar_update (uint.nat j, Ds') m.γdt (xs, Ds') $$ Hdt with Hdt
  icases (ghostVar_split_half m.γdt (1 : Qp) (uint.nat j, Ds')).1 $$ Hdt with ⟨Hd1, Hd2⟩
  ihave HK := dataKB_intro m cl (uint.nat j) Ds' hjD $$ [Hdb HKc Hd2]
  · iframe Hdb HKc Hd2
  -- the old open retires
  imod dataLive_retire n $$ Hlvn with #Hret
  ihave Hfs := bbolt.fileHoldsMDurC_S $$ Hfs
  imod Hclose $$ [Hw Hx Hsp Hn0 Hv2 Hfs HK Hd1 Hlvm Hsn] with -
  · inext; ileft; iunfold dataRep; iexists (dataRecD d Ds'); iframe Hw; iexists (DataPh.live j true m)
    isimp only [dataBodyAt]
    iexists jd, J, is, Ds', uint.nat j
    isplitr
    · ipureintro; exact ⟨by simp [dataRecD_eq], by simp [dataRecD_eq], hR, hjD, hl3⟩
    iframe Hborn Hx Hsp
    isplitl [Hn0 Hv2]
    · iunfold dataDbNameV; iunfold dataDbName
      iframe Hv2
      isplitr; · ipureintro; exact hfs'
      iexists h0; iframe Hn0 Hcr
    iframe Hfs HK Hd1 Hlvm
    rw [dataSnapsB_snapsL c g (dataRecD d Ds') (dataRenPend d Ds') (by simp [dataRecD_eq, dataRenPend])]
    iexact Hsn
  imodintro
  iframe Hnc Ha Hv Hq Htf Hrm
  iexists i0, n
  iframe Hbo Hret

end live

end Robust
end EtcdGrove
end Perennial
