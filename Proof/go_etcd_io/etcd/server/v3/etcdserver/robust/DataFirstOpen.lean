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
* the rep glue `dataFirstOpenGlue`: the body at `.first` lends the file, its half of the claim and the payload to the
  open's update (`γdb` whole set to `(D0, D0)`, the open's constants `γdt` at `(0, D0)` split between the payload's tie
  and the body), and the commit moves it to `.opened` (the record pinned, the view at `.opened`, the one-shot `γk` shot
  at the inode); the abort puts the row back;
* `dataFirstOpen0`, `newFileM` at `dataMdG` from code's side (`dataFOpenIn`) and code's half of the claim, the
  rep-independent part (`dataOpen0K`, `DataRestartOpen.dataOpen0G` over any payload).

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

/-! ## The rep glue: `.first` to `.opened` -/

/-- **The rep glue of the first start's open of an existing file** (the torn path; `dataOpenGlueG`'s `.first`
sibling): code's side `dataFOpenIn` gives the store's update at the store's payload (`dataMdG`'s, D10). Opened at `notCrashed`, the
body at `.first` at `d` (the view's halves agree) with its row state at code's `x` (so its snapshot directory is code's
`J` and its claim's history code's); the row's file at the non-empty `D0` (`dataFirstTie`) is the file `i0` the claim
names (`dbTie` at the claim's coherence) and is lent settled (`dbKeepFS_lendC`), with the body's half of the claim
joined to code's quarter, and the payload `dataKB g.o cl D0 D0` (the lifecycle's `dataKBLeft` at `D0`, `γdb` whole set
to `(D0, D0)`, the open's constants `γdt` at `(0, D0)` split between its tie and the body: D10). The abort puts the row back at `.first`; the commit registers the record (a credit),
moves the views to `.opened`, shoots the one-shot `γk` at `i0`, and closes the body at `.opened` with the bound raised
to code's committed `n'` (every write of `db` below it: the name pending at `i0` for every crash, `dataDbOpened`). -/
theorem dataFirstOpenGlue (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataN) (cl : DataCl GF)
    (g : DataG) (fo : DataFO GF) (γt : GName) (d : DataAbs) (x : Fs.Ino × DirCl × DataSub × backend.Data) (J i0 J0 i1 : Fs.Ino)
    (D0 : backend.Data) (jm : Fs.Ino) (cm : DirCl) (h0 : Fs.NamesH)
    (hx : x.2.2.1 = some (jm, cm, some (J, h0))) (hdb : d.db = some D0) (hne : D0 ≠ ∅) (hpend : d.pend = none)
    (hfs : ∃ cf, theFs GF = some cf) (Qu : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF)
    (hQu : ∀ y : Option (Nat × Nat × Fs.Ino) × Fs.Ino, y.2 = i0 → dataFQu0 c cl g γt d x J i0 D0 y ⊢ Qu y) :
    dataRekeyW cl (((((⊤ : CoPset) \ ↑(dbNs (dataBkPath cfg))) \ ↑Fs.osN) \ ↑Fs.osShN) \ ↑dataN) ∗
    dataFOpenIn c cl g γt d x J0 i1 ⊢
      dataOpenUpdG (dataBkPath cfg) J i0 D0 (dataKB g.o cl) (dataICw g.o fo.IC) (dataOutw g.o fo.Out) fo.gic fo.gout g.γfo Qu
        (dataFPn J) := by
  obtain ⟨cf, hcf0⟩ := hfs
  -- the program's instances are the ones in scope (`FsCtx` is a subsingleton)
  haveI hneF : FsNoErrAll := by
    have hS : cf.S = (inferInstance : ExtSemantics fsExt) :=
      cf.has.sem_eq.symm.trans (inferInstance : HasExt fsExt).sem_eq
    have h1 := cf.ne
    rw [hS] at h1
    exact h1
  have h34 : ∀ hh : Fs.NamesH, Fs.osNames (L := hG.goose_localGS) J (.only [go!"db"]) (DFrac.own Qp.threeQuarters) hh ⊣⊢
      Fs.osNames (L := hG.goose_localGS) J (.only [go!"db"]) (DFrac.own (1 : Qp).half) hh ∗
        Fs.osNames (L := hG.goose_localGS) J (.only [go!"db"]) (DFrac.own Qp.quarter) hh := by
    intro hh
    rw [threeQuarters_halfF]
    exact Fs.osNames_frac (L := hG.goose_localGS) J (.only [go!"db"]) (1 : Qp).half Qp.quarter hh
  simp only [dataOpenUpdG, dataFOpenIn, onFs_eq]
  iintro ⟨Hrk, Hs, Ha, Hvw, Hk, Hdr, Ht, Hlc, %γp, #Hsp⟩ %h %P %W %Pk %hi HPn Hq
  iunfold dataRekeyW at Hrk
  icases Hrk with ⟨%Wk, HWk, #Hrk⟩
  iunfold dataFPn at HPn
  icases HPn with ⟨%hcoh, %n', #Hcl, %hwb⟩
  iapply Fs.osAUnc_coiter _ _ _ iprop(isDataStore c cl g γt ∗ ghostVar g.γa (1 : Qp).half d ∗
      dataView g (.first, J0, i1) ∗ dghostVar g.γk (DFrac.own (1 : Qp).half) (none : Option Fs.Ino) ∗
      ghostVar g.γdr (1 : Qp).half x ∗ token g.γfo ∗ £ 3 ∗ Wk ∗
      Fs.osNames J (.only [go!"db"]) (DFrac.own Qp.quarter) h) _ $$ [] [$Hs $Ha $Hvw $Hk $Hdr $Ht $Hlc $HWk $Hq]
  iintro !> ⟨#Hs, Ha, Hvw, Hk, Hdr, Ht, Hlc, HWk, Hq⟩
  unfold Fs.osAUncPre
  iintro Hnc
  iunfold isDataStore at Hs
  icases Hs with ⟨#Hinv, #HH⟩
  imod inv_acc (E := ((((⊤ : CoPset) \ ↑(dbNs (dataBkPath cfg))) \ ↑Fs.osN) \ ↑Fs.osShN))
    (dataN_sub_openMaskF _) $$ Hinv with ⟨Hi, Hclose⟩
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
  icases Hbody with (⟨%blank, %jd, %cd, %ms, %n, %Dd, %b, %w, %htie, Hfr, Hlife, ⟨%xf, Hfl, %hxf⟩, Hdirs, Hdbf,
    Hsnaps, %p, Hdb, %w, Hdt, Hlv⟩ | HL)
  rotate_left
  · iexfalso; iapply dataFirstLeft_rowC c cl g d x
    isplitl [HL]; · iexact HL
    iexact Hdr
  obtain ⟨hft, hgone, hmk⟩ := htie
  -- code's pin: past the window (`w = false`)
  icases dataSnapsW_pinned c g γp _ _ $$ [Hsnaps] with ⟨%hwm, Hsnaps⟩
  · iframe Hsp Hsnaps
  obtain rfl := dataWin_false hwm
  ihave Hdirs := (dataDirsF_false c g blank jd cd ms n Dd).1 $$ Hdirs
  -- the row state: code's `x`, so the snapshot directory `J` and the claim's history `h0`
  iunfold dataDirs at Hdirs
  icases Hdirs with ⟨%hdirs, Hcd, Hsr, Hcn, Hdr2, %hmt⟩
  icases ghostVar_agree g.γdr _ _ _ _ $$ Hdr Hdr2 with %hxe
  have hms : ms = some (jm, cm, some (J, h0)) := by rw [hxe] at hx; exact hx
  subst hms
  isimp only [dataSubRowA, Bool.false_eq_true, ↓reduceIte] at Hsr
  icases Hsr with ⟨Hcm, Hn2⟩
  icases Fs.osNames_agree J (.only [go!"db"]) _ _ h0 h $$ Hn2 Hq with %hh
  subst hh
  -- the row's data is the abstract state's `D0`
  have hDd : Dd = D0 := by
    rcases hft with ⟨h1, -⟩ | ⟨h1, -⟩
    · simp only [hdb, Option.getD_some] at h1; exact h1.symm
    · rw [hdb] at h1; cases h1
  subst Dd
  -- the lifecycle: not in the removal window (`db` is there), so the carried payload `cl.KBc0 D0 D0`
  iunfold dataFirstLife at Hlife
  icases Hlife with (⟨%hfr, HKL, Hwt⟩ | ⟨%Dw, %hwin, -, -⟩)
  rotate_left
  · iexfalso; ipureintro; rw [hwin.1] at hdb; cases hdb
  iunfold dataKBLeft at HKL
  icases HKL with (⟨%he, -⟩ | ⟨%Dk, %hk, HKc⟩)
  · iexfalso; ipureintro; simp only [hdb, Option.getD_some] at he; exact hne he
  have hDk : Dk = D0 := by rw [hdb] at hk; exact (Option.some.inj hk).symm
  subst Dk
  -- (#92 D28 (1) (α), lead 2026-12-11) the carried payload re-keyed at the generation's names (the caller's update,
  -- which keeps its resource `Wk`: an abort hands the payload back unkeyed and the next attempt re-keys it again)
  imod Hrk $$ %D0 HWk HKc with ⟨HWk, HKc⟩
  -- the row's file: the claim's `i0`
  isimp only [dataDbFirstF, dataDbFirst] at Hdbf
  icases Hdbf with ⟨%hok, Hkf, Hγk, %Jv, %iv, Hvb⟩
  icases dbKeepFS_lendC (G := hG.goose_globalGS) hG.goose_localGS J h0 n blank D0 hne $$ Hkf
    with ⟨%s, %i, %hts, Hf, Hback⟩
  have hi0 : i = i0 := by
    have hv : h0.valAfter J (fun _ => True) go!"db" = some (.file i0) := by
      rw [hcoh.2 (fun _ => True) (fun _ _ => trivial) go!"db" (by simp [NameSet.Mem])]; exact hi
    have h1 := hts.1 (fun _ => True) (fun _ _ _ _ _ => trivial) i0 hv
    rw [hts.2] at h1
    exact Option.some.inj h1
  subst i
  -- (D10) the payload at `(D0, D0)`: `γdb` whole set; the open's constants `γdt` at `(xf, D0)`, split
  imod ghostVar_update ((D0, D0) : backend.Data × backend.Data) g.γdb p $$ Hdb with Hdb
  imod ghostVar_update ((xf, D0) : Nat × backend.Data) g.γdt w $$ Hdt with Hdt
  icases (ghostVar_split_half (A := Nat × backend.Data) g.γdt 1 _).1 $$ Hdt with ⟨Hdt1, Hdt2⟩
  have hxD0 : xf ≤ cl.idx D0 := by rw [hxf.1]; exact Nat.zero_le _
  ihave Hn := (h34 h0).2 $$ [Hn2 Hq]
  · iframe Hn2 Hq
  imod (fupd_mask_subseteq (show (∅ : CoPset) ⊆ ((((⊤ : CoPset) \ ↑(dbNs (dataBkPath cfg))) \ ↑Fs.osN) \
    ↑Fs.osShN) \ ↑dataN from Std.LawfulSet.empty_subset)) with Hmcl
  imodintro
  isplitl [Hn Hf Hdb Hdt2 HKc]
  · iframe Hn
    isplitl [Hf]
    · simp only [bbolt.openFileC, hi]
      iunfold bbolt.fileHoldsMDurCI
      ileft; iexact Hf
    iapply dataKB_intro g.o cl xf D0 hxD0
    iframe Hdb HKc Hdt2
  iframe Hnc
  isplit
  · -- abort: the row back, the body at `.first`
    iintro ⟨Hn, Hf, HK⟩
    ihave Hf : bbolt.fileHoldsMDurC i0 D0 $$ [Hf]
    · isimp only [bbolt.openFileC, hi] at Hf
      iunfold bbolt.fileHoldsMDurCI at Hf
      icases Hf with (Hf | ⟨%he, -⟩)
      · iexact Hf
      · iexfalso; ipureintro; exact hne he
    imod Hback $$ Hf with Hkf
    icases dataKB_live g.o cl D0 D0 $$ [$Hlv $HK] with ⟨Hlv, Hdb, HKc, HT⟩
    iunfold dataKBTie at HT
    icases HT with ⟨%w2, Hw2, -⟩
    icases ghostVar_agree g.γdt _ _ _ _ $$ Hdt1 Hw2 with %hw2
    subst hw2
    ihave Hdt := (ghostVar_split_half (A := Nat × backend.Data) g.γdt 1 _).2 $$ [Hdt1 Hw2]
    · iframe Hdt1 Hw2
    imod Hmcl with -
    icases (h34 h0).1 $$ Hn with ⟨Hn2, Hq⟩
    imod Hclose $$ [Hw Hfr HKc Hwt Hfl Hcd Hcm Hn2 Hcn Hdr2 Hkf Hγk Hvb Hsnaps Hdb Hdt Hlv] with -
    · inext; ileft; iunfold dataRep; iexists d; iframe Hw; iexists DataPh.first
      isimp only [dataBodyAt]
      ileft
      iexists blank, jd, cd, (some (jm, cm, some (J, h0)) : DataSub), n, D0, b, false
      isplitr; · ipureintro; exact ⟨hft, hgone, hmk⟩
      iframe Hfr
      isplitl [HKc Hwt]
      · iunfold dataFirstLife
        ileft
        iframe Hwt
        isplitr; · ipureintro; exact hfr
        iapply dataKBLeft_some cl hdb $$ HKc
      isplitl [Hfl]
      · iexists xf; iframe Hfl; ipureintro; exact hxf
      isplitl [Hcd Hcm Hn2 Hcn Hdr2]
      · iapply (dataDirsF_false c g blank jd cd _ _ _).2
        iunfold dataDirs
        isplitr; · ipureintro; exact hdirs
        iframe Hcd Hcn Hdr2
        isplitl [Hcm Hn2]
        · isimp only [dataSubRowA, Bool.false_eq_true, ↓reduceIte]
          iframe Hcm Hn2
        · ipureintro; exact hmt
      isplitl [Hkf Hγk Hvb]
      · isimp only [dataDbFirstF, dataDbFirst]
        iframe Hkf Hγk
        isplitr; · ipureintro; exact hok
        iexists Jv, iv; iexact Hvb
      isplitl [Hsnaps]
      · iapply dataSnapsW_of_B; iexact Hsnaps
      iexists ((D0, D0) : backend.Data × backend.Data); iframe Hdb
      iexists ((xf, D0) : Nat × backend.Data); iframe Hdt Hlv
    imodintro
    try dsimp only
    iframe Ha Hvw Hk Hdr Ht Hlc HWk Hq
    iunfold isDataStore
    iframe Hinv HH
  · -- commit: the record pinned, the body at `.opened`
    iintro %xx
    rcases xx with ⟨_ | ⟨y, s', ii⟩, i'⟩
    · simp only [crOut]
      iintro ⟨%hcr, #Hrec, Hn⟩
      have hx' : i' = i0 := by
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
        (dataHN_sub_openMaskF _) $$ Hreg with ⟨Hrb, Hclose2⟩
      imod lc_fupd_elim_later $$ Hl1 Hrb with Hrb
      iunfold dataHB at Hrb
      icases Hrb with ⟨Hps, Hpr, Hpk⟩
      imod dataReg_add g.γpr (recHandle c cl g) (i0, D0, g.γfo, g.o) $$ [Hpr] with ⟨Hpr, #Hpin⟩
      · iframe Hpr
        iunfold recHandle
        iexists dataKB g.o cl, dataICw g.o fo.IC, dataOutw g.o fo.Out, fo.gic, fo.gout, P, W, Pk
        isplitr; · ipureintro; rfl
        iexact Hrec
      imod Hclose2 $$ [Hps Hpr Hpk] with -
      · inext; iunfold dataHB; iframe Hps Hpr Hpk
      -- the views at `.opened`, the one-shot shot at `i0`
      imod dataView_update g _ _ (DataPh.opened, J, i0) $$ Hvw Hvb with ⟨Hvw, Hvb⟩
      imod dghostVar_update_halves (some i0 : Option Fs.Ino) g.γk _ _ $$ Hk Hγk with ⟨-, Hγk⟩
      imod dghostVar_persist g.γk _ (some i0 : Option Fs.Ino) $$ Hγk with #Hγk
      icases (h34 h0).1 $$ Hn with ⟨Hn2, Hq⟩
      -- the bound raised to code's committed `n'`: every crash finds `db` at `i0`
      have hN : ∀ K : Nat → Prop, (∀ y e E, (y, e, E) ∈ h0.ents → y < max n n' → K y) →
          pendNamed i0 (h0.valAfter J K go!"db") := by
        intro K hK
        right
        rw [valAfter_congr_writesF h0 J K (fun _ => True) go!"db"
          (fun xe hxe hw => ⟨fun _ => trivial, fun _ => hK xe.1 xe.2.1 xe.2.2 hxe
            (Nat.lt_of_lt_of_le (hwb xe hxe hw) (Nat.le_max_right n n'))⟩),
          hcoh.2 (fun _ => True) (fun _ _ => trivial) go!"db" (by simp [NameSet.Mem])]
        exact hi
      ihave Hcn' : iprop(osCommitLb (max n n')) $$ [Hcn]
      · rcases Nat.le_total n n' with hle | hle
        · rw [Nat.max_eq_right hle]; iexact Hcl
        · rw [Nat.max_eq_left hle]; iexact Hcn
      isimp only [DataSub.snapMade, Bool.not_false, Bool.and_true] at Hsnaps
      imod Hclose $$ [Hw Hfr Hfl Hcd Hcm Hn2 Hcn' Hdr2 Hvb Ht Hl2 Hl3 Hdt1 Hsnaps Hlv] with -
      · inext; ileft; iunfold dataRep; iexists d; iframe Hw; iexists DataPh.opened
        isimp only [dataBodyAt]
        iexists blank, jd, cd, (some (jm, cm, some (J, h0)) : DataSub), max n n', D0, i0, D0, D0, b, xf
        isplitr
        · ipureintro
          refine ⟨⟨hdb, .inl ⟨hpend, rfl⟩⟩, ?_, dataMkDur_mono (Nat.le_max_left n n') (hmk rfl rfl), hfr, ?_, ?_, hxf.1⟩
          · intro K hK hg
            exact hgone K (fun c hc y e E hm hy => hK c hc y e E hm (Nat.lt_of_lt_of_le hy (Nat.le_max_left n n'))) hg
          · rw [hxf.1]; exact Nat.zero_le _
          · rw [hxf.1]; exact Nat.zero_le _
        iframe Hfr Hfl
        isplitl [Hcd Hcm Hn2 Hcn' Hdr2]
        · iunfold dataDirs
          isplitr
          · ipureintro
            obtain ⟨d1, d2, d3, d4, d5⟩ := hdirs
            exact ⟨d1, d2, d3, d4, fun K hK => d5 K (fun c hc y e E hm hy =>
              hK c hc y e E hm (Nat.lt_of_lt_of_le hy (Nat.le_max_left n n')))⟩
          iframe Hcd Hcn' Hdr2
          isplitl [Hcm Hn2]
          · isimp only [dataSubRowA, Bool.false_eq_true, ↓reduceIte]
            iframe Hcm Hn2
          · ipureintro; exact hmt
        isplitl [Hvb Ht Hl2 Hl3]
        · isimp only [dataDbOpened]
          isplitr
          · ipureintro; exact ⟨⟨cf, hcf0⟩, hN⟩
          iexists g.γfo
          iframe Hpin Ht Hl2 Hl3 Hγk
          iexists J; iexact Hvb
        iframe Hdt1 Hsnaps Hlv
      imodintro
      iapply hQu (none, i0) rfl
      iunfold dataFQu0
      isimp only [onFs_eq]
      isplitl [Ha Hvw Hdr]
      · iunfold dataFOpenW
        iunfold isDataStore
        iframe Hinv HH Ha Hvw Hdr Hpin
      iexists h0
      iexact Hq
    · simp only [crOut]
      iintro ⟨-, -, %hc, -⟩
      exact absurd (hi.symm.trans hc.1) (Option.some_ne_none _)

/-- **The torn open's `newFileM`** (the first start's crash-mode open of the existing `db` at `D0 ≠ ∅`, the data
store's part of `btfTornOpen.law`; D10: at the store's mode `dataMdG`, its step and sync laws `dataKBStep_holds` from
the client's at `fo.IC`/`fo.Out`): code's half of the claim on `db` of `J` naming `i0` with its facts (`Pn`, with `hPn : Pn = dataFPn J`: written
inside `onFs`'s body, `dataFPn J h` would be elaborated at the binder's file-extension instances, not the ones in scope
that `dataOpen0K`'s `Pn` and the glue use, and the two do not unify; naming it outside the body fixes the instances;
callers pass `rfl`),
code's side `dataFOpenIn` at the row state `x` naming `J` and the claim `h0`, the client's step and sync laws and the
mode's saved predicates give `newFileM` at `dataMdG g cl`, its update leaving `dataFQu0` (the body at `.opened`) and its frame `dataFQc0`. -/
theorem dataFirstOpen0 (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataN) (cl : DataCl GF)
    (g : DataG) (fo : DataFO GF) (γt : GName) (d : DataAbs) (x : Fs.Ino × DirCl × DataSub × backend.Data) (J i0 J0 i1 : Fs.Ino)
    (D0 : backend.Data) (jm : Fs.Ino) (cm : DirCl) (h0 : Fs.NamesH)
    (hx : x.2.2.1 = some (jm, cm, some (J, h0))) (hdb : d.db = some D0) (hne : D0 ≠ ∅) (hpend : d.pend = none)
    (dsn : GoString) (hnf : cfg.UnsafeNoFsync' = false) (hdst : dataBkPath cfg = child dsn go!"db")
    (Pn : Fs.NamesH → IProp GF) (hPn : Pn = dataFPn J) :
    onFs iprop(∃ (R : Fs.Roots) (dr b : GoString) (dq : DFrac) (qc : Qp) (h : Fs.NamesH),
        ⌜dataBkPath cfg = child dr b ∧ NameOk b ∧ h.cur !! b = some (.file i0) ∧ PathFits (dataBkPath cfg)⌝ ∗
        osInv ∗ osSharedInv R ∗ osPathS R dr dq J ∗ osCallPerm (callKey R dr) qc ∗
        osNames J (.only [b]) (DFrac.own srvRowShare) h ∗ □ Pn h) ∗
      dataRekeyW cl (((((⊤ : CoPset) \ ↑(dbNs (dataBkPath cfg))) \ ↑Fs.osN) \ ↑Fs.osShN) \ ↑dataN) ∗
      dataFOpenIn c cl g γt d x J0 i1 ∗ kbStepI cl.KBc fo.IC ∗ kbSyncI cl.KBc fo.Out ∗
      dataFOIn g fo ⊢
    ∀ (P : BParams) (W Pk : BNames → IProp GF),
      newFileM (dataBkPath cfg) cfg.UnsafeNoFsync' D0 (dataFQu0 c cl g γt d x J i0 D0)
        (fun y => iprop(⌜y.2 = i0⌝ ∗ dataFQc0 cfg c cl g γt d x J i0 D0)) P W Pk (dataMdG g cl fo) := by
  subst hPn
  rcases hfs : theFs GF with _ | cf
  · simp only [onFs_none hfs]
    iintro ⟨Hf, -⟩
    iexfalso; iexact Hf
  iintro ⟨Hn0, Hrk, Hin, #Hst, #Hsy, #Hfo⟩
  iunfold dataFOIn at Hfo
  icases Hfo with ⟨#Hsv, #Hso⟩
  ihave Hupd := dataFirstOpenGlue cfg c cl g fo γt d x J i0 J0 i1 D0 jm cm h0 hx hdb hne hpend ⟨cf, hfs⟩ _
    (fun _ _ => .rfl) $$ [Hrk Hin]
  · iframe Hrk Hin
  ihave Hkb := dataKBStep_holds g.o cl fo.IC fo.Out $$ []
  · isplitl []
    · iexact Hst
    · iexact Hsy
  icases Hkb with ⟨#Hst', #Hsy'⟩
  unfold dataMdG dataMd dataMdO
  iapply dataOpen0K cfg J i0 D0 (dataKB g.o cl) (fun Dl Dc => dataKB_timeless g.o cl Dl Dc)
    (dataICw g.o fo.IC) (dataOutw g.o fo.Out)
    fo.gic fo.gout g.γfo dsn hnf hdst (dataFOpenW c cl g γt d x J i0 D0) _ _
    (fun _ _ => by unfold dataFQu0; exact .rfl)
    (fun y hy => by
      unfold dataFQc0
      iintro ⟨HW, Hn⟩
      iframe HW Hn
      ipureintro; exact hy) (dataFPn J)
  iframe Hn0 Hsv Hso Hupd Hst' Hsy'

end modes

end Robust
end EtcdGrove
end Perennial
