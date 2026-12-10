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

end live

end Robust
end EtcdGrove
end Perennial
