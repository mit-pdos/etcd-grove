/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, H7-dataB, 2026-12-09; not for landing on its own).** The first start's crash-mode open of an
existing backend file (the torn `haveWAL` path's `bootstrapBackend(cfg, true)`, `btfTornOpen.law`), on the data store's
side (ledger "the first start's torn open lend"):

* the open's mode `dataMdG` (the store's payload `dataKB g.o cl` at the store's `fo.IC`/`fo.Out`, `fo.gic`/`fo.gout`),
  on both the create and the torn path: (D10, H7-D10e 2026-12-09, ledger "D10") the payload's step and sync laws are
  the client's (`dataKBStep_holds`), so the torn path needs no mode of its own (the frozen payload `dataKBT`, its
  `dataTornMd` and the unstatable `btfTornIc.law` are deleted);
* the row's lend at `.first` (`dbKeepFS_lendC`, `dbKeepFS_ofFileC`): the settled file of a non-empty row (`dbKeepFS`,
  F2) as the crash-mode `Open` takes it;
* the first open's code side (`dataFOpenIn`, `dataFOpenW`, `dataFQu0`, `dataFQc0`) and `dataOpen0K`, the rep-independent
  part of a crash-mode open (`DataRestartOpen.dataOpen0G` over any payload). (#92 D28 (1) C6 (b2), E #92 7614541191) The
  rep glue and `newFileM` of the first open are `btfOpenGlue`'s (`BtFOpenC`); this file's earlier glue
  (`dataFirstOpenGlue`, `dataFirstOpen0`) and its re-key input `dataRekeyW` were dead and are deleted: the first open's
  re-key happens in `wal.Exist`'s false branch (`DataCl.KBrekey0`, `dataKBLeftU`).

Code's inputs beyond `btfFx0`'s: the claim's coherence and a committed bound on its writes of `db` (`dataFPn`), the
the client's step and sync laws at `fo.IC`/`fo.Out` with their saved predicates at `fo.gic`/`fo.gout`, and `d.db = some D0` with
`D0 ≠ ∅` (`btfTornOpen.law`'s premise, SCAFFOLD.md). Defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRestartOpen

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProofMode Fs backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

/-! ## The row's file, lent at `.first` -/

section lend
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- **A settled file back into the settled row** at the state ghost `γk` (both halves), at any `blank` whose data
restriction the data meets (`dbKeepF_ofFile`'s image arm, at `dbIdleS`). -/
theorem dbKeepFS_ofFileC (L : GooseLocalGS GF) [sem : @go.Semantics _ L.goose_go_local_context _] (js : Ino)
    (hs : NamesH) (n : Nat) (blank : Bool) (D : bbolt.Data) (γk : GName) (s0 : CState) (i : Ino)
    (htie : ∀ x : CSt, dbTie js hs n (some (i, x)))
    (hD : D = ∅ ∨ D = (∅ : bbolt.Data).insert go_etcd_io.etcd.server.v3.storage.schema.metaName ∅ ∨
      blank = true) :
    ⊢ ghostVar γk (1 : Qp).half s0 -∗ ghostVar γk (1 : Qp).half s0 -∗
      bbolt.fileHoldsMDurC (hG := ⟨G, L⟩) i D ==∗ dbKeepFS (L := L) js hs n blank D := by
  haveI : ∀ bs, Persistent (bbolt.boltImageRcpt (hG := ⟨G, L⟩) bs) :=
    fun bs => bbolt.boltImageRcpt_persistent (hG := ⟨G, L⟩) (sem := sem) bs
  iintro Hv1 Hv2 Hf
  unfold bbolt.fileHoldsMDurC
  icases Hf with ⟨%m, %bs, Hm, Hb, %hm, #Hrc⟩
  obtain ⟨hmaps, hsz, hlo, hhi, hpos, hcut, hxs, himg, hlen⟩ := hm
  imod ghostVar_update_halves (some (i, durSt m bs) : CState) γk _ _ $$ Hv1 Hv2 with ⟨Hv1, Hv2⟩
  icases csStartRes_split (L := L) (some (i, durSt m bs))
    (fun i' x e => by cases e; exact ⟨rfl, Nat.le_refl _⟩) $$ [Hm Hb] with ⟨Hi, Ht⟩
  · dsimp only [csStartRes, durSt]; iframe Hm; iexact Hb
  imodintro
  unfold dbKeepFS
  iexists γk, some (i, durSt m bs)
  iframe Hv1 Hi
  isplitr
  · unfold dbStOk
    imodintro
    iintro %f %hc
    have := durSt_crashed hlo hhi hc
    unfold dbGoodI; iright; iexists D
    rw [this]
    iframe Hrc
    ipureintro
    refine ⟨himg, hlen, ?_⟩
    rcases hD with hD | hD | hb
    · exact .inr ⟨hpos, .inl hD⟩
    · exact .inr ⟨hpos, .inr hD⟩
    · exact .inl hb
  isplitr
  · ipureintro; exact htie _
  iframe Hv2 Ht
  isplitr
  · ipureintro
    show (durSt m bs).Wf
    simp only [CSt.Wf, durSt, List.length_map]
    exact ⟨hsz.symm, Nat.le_refl _, Nat.zero_le _, trivial⟩
  unfold dbIdleS
  iexists m, bs
  isplitr; · ipureintro; rfl
  iright
  isplitr; · ipureintro; exact ⟨hmaps, hsz, hlo, hhi, himg, hlen⟩
  iframe Hrc
  ipureintro; exact ⟨hpos, hcut, hxs, hD⟩

/-- **The settled row's file, lent** (`dbKeepF_lendFile` at `dbIdleS`, any `blank`): at non-empty data the row's state
is a file `i` (`dbIdleS`'s `none` arm is at `∅`) in its image arm (the `init` arm is at `∅`), settled: the crash-mode
`Open`'s `fileHoldsMDurC`, with a wand putting it back. -/
theorem dbKeepFS_lendC (L : GooseLocalGS GF) [sem : @go.Semantics _ L.goose_go_local_context _] (js : Ino)
    (hs : NamesH) (n : Nat) (blank : Bool) (D : bbolt.Data) (hD0 : D ≠ ∅) :
    dbKeepFS (L := L) js hs n blank D ⊢ ∃ (s : CState) (i : Ino), ⌜dbTie js hs n s ∧ sIno s = some i⌝ ∗
      bbolt.fileHoldsMDurC (hG := ⟨G, L⟩) i D ∗
      (bbolt.fileHoldsMDurC (hG := ⟨G, L⟩) i D ==∗ dbKeepFS (L := L) js hs n blank D) := by
  iintro H
  iunfold dbKeepFS at H
  icases H with ⟨%γk, %s, Hv1, Hi, -, %htie, Hv2, Ht, -, Hid⟩
  rcases s with _ | ⟨i, x⟩
  · unfold dbIdleS
    icases Hid with %hD
    iexfalso; ipureintro; exact hD0 hD
  have htie' : ∀ x' : CSt, dbTie js hs n (some (i, x')) := fun x' K hK j hj => htie K hK j hj
  iexists some (i, x), i
  isplitr; · ipureintro; exact ⟨htie, rfl⟩
  unfold dbIdleS
  icases Hid with ⟨%m, %bs, %hx, Hid⟩
  subst hx
  dsimp only [invResS, thrResS, metaRes, durSt]
  icases Hi with ⟨Hm1, Hb1⟩
  icases Ht with ⟨Hm2, Hb2⟩
  ihave Hm := (osMeta_halves (L := L) i m).2 $$ [Hm1 Hm2]
  · iframe Hm1 Hm2
  ihave Hb := (idleBytes_whole (L := L) i ⟨m, bs.map durB, 0, 0, .idle⟩ rfl (Nat.le_refl _)).2 $$ [Hb1 Hb2]
  · iframe Hb1 Hb2
  icases Hid with (⟨%hI, %hD⟩ | ⟨%hm, Hrc, %hD⟩)
  · iexfalso; ipureintro; exact hD0 hD
  obtain ⟨hmaps, hsz, hlo, hhi, himg, hlen⟩ := hm
  obtain ⟨hpos, hcut, hxs, hDr⟩ := hD
  isplitl [Hm Hb Hrc]
  · unfold bbolt.fileHoldsMDurC
    iexists m, bs
    iframe Hm Hb Hrc
    ipureintro; exact ⟨hmaps, hsz, hlo, hhi, hpos, hcut, hxs, himg, hlen⟩
  iintro Hf
  iapply dbKeepFS_ofFileC L js hs n blank D γk _ i htie' hDr $$ Hv1 Hv2 Hf

end lend

/-! ## The modes and code's side -/

section modes
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]

/-- **The first start's open's mode** (the first start's crash-mode open, on the no-WAL path and, D10, the torn
`haveWAL` path): `dataMd` at the open's inputs `fo` (#92 D28 (2): the certificate and output, saved at `fo.gic`/`fo.gout`) and the
open token `g.γfo`. -/
def dataMdG (g : DataG) (cl : DataCl GF) (fo : DataFO GF) : BModeF HasLC.hasLC GF :=
  dataMd g cl fo.IC fo.Out fo.gic fo.gout g.γfo

/-- **Code's facts on its claim** (`dataOpenUpdG`'s `Pn`): coherent, and its writes of `db` below a committed bound
`n'` (so a crash keeping the committed prefix finds `db` as it is). -/
def dataFPn (J : Fs.Ino) (h : Fs.NamesH) : IProp GF :=
  iprop(⌜HistCoh h J (.only [go!"db"])⌝ ∗ ∃ n' : Nat, osCommitLb n' ∗ ⌜dbWritesBelow J h n'⌝)

instance dataFPn_persistent (J : Fs.Ino) (h : Fs.NamesH) : Persistent (dataFPn (GF := GF) J h) := by
  unfold dataFPn; infer_instance

/-- **Code's side the first open takes** (`btfFx0`'s `dataCodeFx` parts the glue moves): the store, the abstract
state's half, the view at `.first`, the one-shot's half, the row state's half `x`, the open's token, three credits, and
the snapshot directory's pin (set at `bootstrapSnapshot`'s return, `btfFx0`'s: it refutes the window, `dataSnapsB_pinned`). -/
def dataFOpenIn (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs)
    (x : Fs.Ino × DirCl × DataSub × backend.Data) (J0 i1 : Fs.Ino) : IProp GF :=
  iprop(isDataStore c cl g γt ∗ ghostVar g.γa (1 : Qp).half d ∗ dataView g (.first, J0, i1) ∗
    dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Fs.Ino) ∗ ghostVar g.γdr (1 : Qp).half x ∗
    token g.γfo ∗ £ 3 ∗ ∃ γp : GName, dataPin g.γps γp)

/-- **Code's witness after the first open's commit**: the store, the abstract state's half, the view at
`(.opened, J, i0)`, the row state's half, the record's pin at `(i0, D0, g.γfo)`. -/
def dataFOpenW (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs)
    (x : Fs.Ino × DirCl × DataSub × backend.Data) (J i0 : Fs.Ino) (D0 : backend.Data) : IProp GF :=
  iprop(isDataStore c cl g γt ∗ ghostVar g.γa (1 : Qp).half d ∗ dataView g (.opened, J, i0) ∗
    ghostVar g.γdr (1 : Qp).half x ∗ dataPinK g.γpr (i0, D0, g.γfo, g.o))

/-- **The first open's update output** (`newFileM`'s `Qc`): the witness and the update's quarter of the claim. -/
def dataFQu0 (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs)
    (x : Fs.Ino × DirCl × DataSub × backend.Data) (J i0 : Fs.Ino) (D0 : backend.Data) :
    Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF :=
  fun _ => iprop(dataFOpenW c cl g γt d x J i0 D0 ∗
    onFs iprop(∃ hh : Fs.NamesH, Fs.osNames J (.only [go!"db"]) (DFrac.own Qp.quarter) hh))

/-- **The first open's frame** (`newFileM`'s `Qo`): the witness and code's half of the claim back. -/
def dataFQc0 (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataN) (cl : DataCl GF) (g : DataG)
    (γt : GName) (d : DataAbs) (x : Fs.Ino × DirCl × DataSub × backend.Data) (J i0 : Fs.Ino) (D0 : backend.Data) :
    IProp GF :=
  iprop(dataFOpenW c cl g γt d x J i0 D0 ∗ onFs (nameAtFQJ (dataBkPath cfg) srvRowShare i0 J))

private theorem threeQuarters_halfF : Qp.threeQuarters = (1 : Qp).half + Qp.quarter :=
  Subtype.ext (by simp only [Qp.val_half, Qp.val_one, Qp.val_add, Qp.val_quarter, Qp.val_threeQuarters]; grind)

private theorem srvRowShare_quartersF : srvRowShare = Qp.quarter + Qp.quarter :=
  Subtype.ext (by simp only [srvRowShare, Qp.val_half, Qp.val_one, Qp.val_add, Qp.val_quarter]; grind)

private theorem dataN_sub_openMaskF (p : GoString) :
    (↑dataN : CoPset) ⊆ (((⊤ : CoPset) \ ↑(dbNs p)) \ ↑Fs.osN) \ ↑Fs.osShN := by
  have h0 : (↑dataN : CoPset) ## ↑(dbNs p) := by
    unfold dataN dbNs; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have h1 := dataN_osN
  have h2 := dataN_osShN
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2
    ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => h0 q ⟨hq, hn⟩⟩, fun hn => h1 q ⟨hq, hn⟩⟩,
    fun hn => h2 q ⟨hq, hn⟩⟩

private theorem dataHN_sub_openMaskF (p : GoString) :
    (↑dataHN : CoPset) ⊆ ((((⊤ : CoPset) \ ↑(dbNs p)) \ ↑Fs.osN) \ ↑Fs.osShN) \ ↑dataN := by
  have h0 : (↑dataHN : CoPset) ## ↑(dbNs p) := by
    unfold dataHN dbNs; exact ndot_preserve_disjoint_r _ (ndot_ne_disjoint nroot (by decide))
  have h1 : (↑dataHN : CoPset) ## ↑Fs.osN := by unfold dataHN Fs.osN; exact ndot_ne_disjoint nroot (by decide)
  have h2 : (↑dataHN : CoPset) ## ↑Fs.osShN := by unfold dataHN Fs.osShN; exact ndot_ne_disjoint nroot (by decide)
  have h3 := dataN_dataHN
  intro q hq
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨Iris.Std.LawfulSet.mem_diff.2
    ⟨Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => h0 q ⟨hq, hn⟩⟩, fun hn => h1 q ⟨hq, hn⟩⟩,
    fun hn => h2 q ⟨hq, hn⟩⟩, fun hn => h3 q ⟨hn, hq⟩⟩

private theorem valAfter_congr_writesF (h : NamesH) (j : Ino) (K K' : Nat → Prop) (b : GoString)
    (hK : ∀ xe ∈ h.ents, xe.2.1.op.Writes j b → (K xe.1 ↔ K' xe.1)) : h.valAfter j K b = h.valAfter j K' b := by
  classical
  unfold NamesH.valAfter
  have e : h.ents.filter (fun xe => decide (K xe.1 ∧ xe.2.1.op.Writes j b)) =
      h.ents.filter (fun xe => decide (K' xe.1 ∧ xe.2.1.op.Writes j b)) :=
    List.filter_congr (fun xe hxe => by
      by_cases hw : xe.2.1.op.Writes j b
      · simp only [hK xe hxe hw]
      · simp only [hw, and_false])
  rw [e]

/-- **`DataRestartOpen.dataOpen0G` over any payload** (the rep-independent part of a crash-mode open: code's half of
the claim split in quarters, the directory's side kept for the closing wand), at the mode `.crash KB IC Out gic gout
γo`. -/
theorem dataOpen0K (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (J i0 : Fs.Ino) (D : backend.Data)
    (KB : backend.Data → backend.Data → IProp GF) (hKBt : ∀ Dl Dn, Timeless (KB Dl Dn))
    (IC : backend.Data → backend.Data → IProp GF) (Out : backend.Data → IProp GF) (gic gout γo : GName)
    (dsn : GoString) (hnf : cfg.UnsafeNoFsync' = false) (hdst : dataBkPath cfg = child dsn go!"db")
    (A : IProp GF) (Qu Qo : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (hQu : ∀ x : Option (Nat × Nat × Fs.Ino) × Fs.Ino, x.2 = i0 →
      Qu x ⊢ A ∗ onFs iprop(∃ hh : Fs.NamesH, Fs.osNames J (.only [go!"db"]) (DFrac.own Qp.quarter) hh))
    (hQo : ∀ x : Option (Nat × Nat × Fs.Ino) × Fs.Ino, x.2 = i0 →
      A ∗ onFs (nameAtFQJ (dataBkPath cfg) srvRowShare i0 J) ⊢ Qo x) (Pn : Fs.NamesH → IProp GF) :
    onFs iprop(∃ (R : Fs.Roots) (d b : GoString) (dq : DFrac) (qc : Qp) (h : Fs.NamesH),
        ⌜dataBkPath cfg = child d b ∧ NameOk b ∧ h.cur !! b = some (.file i0) ∧ PathFits (dataBkPath cfg)⌝ ∗
        osInv ∗ osSharedInv R ∗ osPathS R d dq J ∗ osCallPerm (callKey R d) qc ∗
        osNames J (.only [b]) (DFrac.own srvRowShare) h ∗ □ Pn h) ∗
      kbStepI KB IC ∗ kbSyncI KB Out ∗
      savedPredOwn gic DFrac.discard (fun p : backend.Data × backend.Data => IC p.1 p.2) ∗
      savedPredOwn gout DFrac.discard Out ∗ dataOpenUpdG (dataBkPath cfg) J i0 D KB IC Out gic gout γo Qu Pn ⊢
    ∀ (P : BParams) (W Pk : BNames → IProp GF),
      newFileM (dataBkPath cfg) cfg.UnsafeNoFsync' D Qu Qo P W Pk (.crash KB IC Out gic gout γo rfl hKBt) := by
  rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
  · simp only [onFs_none hfs]
    iintro ⟨Hf, -⟩
    iexfalso; iexact Hf
  letI := S; letI := ok; letI := has
  have hdb : NameOk go!"db" := by unfold NameOk; decide
  have hsplit : ∀ hh : NamesH, osNames (L := hG.goose_localGS) J (.only [go!"db"]) (DFrac.own srvRowShare) hh ⊣⊢
      osNames (L := hG.goose_localGS) J (.only [go!"db"]) (DFrac.own Qp.quarter) hh ∗
        osNames (L := hG.goose_localGS) J (.only [go!"db"]) (DFrac.own Qp.quarter) hh := by
    intro hh
    rw [srvRowShare_quartersF]
    exact osNames_frac (L := hG.goose_localGS) J (.only [go!"db"]) Qp.quarter Qp.quarter hh
  iintro ⟨Hn0, Hstep, Hsync, Hsv, Hso, Hupd⟩ %P %W %Pk
  simp only [newFileM, dataOpenUpdG, onFs_some hfs]
  icases Hn0 with ⟨%R, %dr, %b, %dq, %qc, %h, %hp, #Hinv, #Hsh, Hp, Hc, Hn, #HPn⟩
  obtain ⟨hpath, hb, hi, hfit⟩ := hp
  have hbdb : b = go!"db" := by
    have h1 := congrArg baseOf (hpath.symm.trans hdst)
    rwa [Fs.baseOf_child' _ _ hb, Fs.baseOf_child' _ _ hdb] at h1
  subst hbdb
  icases osPathS_dfracHalf R dr dq J $$ Hp with ⟨Hp, Hp2⟩
  icases (osCallPerm_halves (callKey R dr) qc).1 $$ Hc with ⟨Hc, Hc2⟩
  icases (hsplit h).1 $$ Hn with ⟨Hn, Hq⟩
  isplitr
  · ipureintro; exact hnf
  isplitr [Hstep Hsync Hsv Hso]
  rotate_left
  · iframe Hstep Hsync Hsv Hso
  iexists J, go!"db", NameSet.only [go!"db"], h, some Qp.quarter, Qp.threeQuarters
  simp only [osCrOwn, osCrSplit]
  isplitr
  · ipureintro
    exact ⟨by simp [NameSet.Mem], Qp.quarter_add_threeQuarters, fun J hJ => by simp [hi] at hJ⟩
  isplitl [Hp Hc]
  · iunfold nameDirF
    iexists R, dr, dfracHalf dq, qc.half
    iframe Hinv Hsh Hp Hc
    ipureintro; exact ⟨hpath, hb, hfit⟩
  isplitl [Hq]
  · iexact Hq
  isplitl [Hupd Hn]
  · iapply Hupd $$ %h %P %W %Pk %hi HPn Hn
  iintro %x %oc
  rcases oc with _ | ⟨y, s, i⟩
  · simp only [osCrOutO, crOut]
    iintro %hcr HQ Hout
    have hx : x.2 = i0 := by
      simp only [crIno] at hcr
      rw [hi] at hcr
      injection hcr with hcr
      injection hcr with hcr
      exact hcr.symm
    ihave HQ := hQu x hx $$ HQ
    isimp only [onFs_some hfs] at HQ
    icases HQ with ⟨HW, %h', Hq'⟩
    icases osNames_agree J (.only [go!"db"]) _ _ h' h $$ Hq' Hout with %hh
    subst hh
    ihave Hn := (hsplit h').2 $$ [Hq' Hout]
    · iframe Hq' Hout
    iapply hQo (none, x.2) hx
    iframe HW
    isimp only [nameAtFQJ, onFs_some hfs]
    iexists R, dr, go!"db", dfracHalf dq, qc.half, h'
    iframe Hinv Hsh Hp2 Hc2 Hn
    ipureintro; exact ⟨hpath, hb, hi, hfit⟩
  · simp only [osCrOutO, crOut]
    iintro - - ⟨%hc, -⟩
    exact absurd (hi.symm.trans hc.1) (Option.some_ne_none _)

end modes

end Robust
end EtcdGrove
end Perennial
