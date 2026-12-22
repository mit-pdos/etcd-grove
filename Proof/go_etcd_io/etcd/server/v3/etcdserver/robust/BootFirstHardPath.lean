/- Lean-first (no Rocq counterpart).

**`bootstrap`'s whole `haveWAL` path at a first start's hard-stopped blank WAL ends in `Fatal` or an error** (F12 (D1)
step 3, the steps before `bootstrapWALFromSnapshot`, 2026-12-10; `memberAreasLeft`'s case (D), `BootLeft.lean`).
`BootFirstHard.lean` proved the last step (`bootFirstG.haveTorn_hard`, at the input `bootFirstG.hardFh2`); this file
proves the two before it at inputs that carry the WAL's files and the hard-stop witness through to it, so that
`BootFirstG.lean`'s three `haveWAL` laws hold together (`bootFirstG.haveWAL_hard`):

* the files: `walFilesRH` (`walFilesRT`, nothing purged, with `walDecStopI` at the same incarnation: what case (D)'s
  `walAreaTornA` holds once `Unsaved`'s pin has minted the witness, `walFilesRT_RH`);
* `bootstrapBackend(cfg, true)` (`bootFirstG.haveBackend_hard`): `bootstrapBackend.specRestartAt`'s instance at
  `nt = true` and the form `walFilesRH` (no revival: the witness refutes `walTornI`, `WalFs.walTornI_not_hard`, so
  `ValidSnapshotEntries` returns the files' own pairs, `wal.ValidSnapshotEntries.specFilesAt_H`, or an error). Go:
  `recoverSnapshot`'s `ValidSnapshotEntries` fails at a decoder error (a hard stop: CRC or `proto`), which
  `bootstrap` returns; past a `Type`-0 record it reads on (no `default` arm) and returns the base pair;
* `fileutil.IsDirWriteable(cfg.WALDir())` (`bootFirstG.haveDirW_hard`, `bootstrapWalDirWriteable.spec`, the
  incarnation and its witness kept);
* `bootstrapWALFromSnapshot` (`bootFirstG.haveTorn_hardH`): the record's snapshot is at the files' base pair, the
  newest valid pair of a cut-`0` history (`walFilesRH_snapTH`), so the input is `hardFh2`'s.

`bootFirstG.unsaved_tornA` (for #85's `bootLeft` chain): `wal.Unsaved` on `walAreaTornA` answers `(true, nil)` with
the area back, or another answer with the area's share, its directory facts and its files with either witness
(`walFilesRH`, or the torn `walFilesTorn`), or the file system failed on the WAL directory.

Not here: the torn witness (`walTornI`, a crash-recorded tear): `ValidSnapshotEntries` may then return any list
(`nt = false`, `bootstrapBackend.specRestartT`'s snapshot directory and revival). Defs tier: every callee spec is a
hypothesis; the linking module takes `bootstrapBackend.wp_proofRestartAt true walFilesRH …` over
`recoverSnapshot.wp_proofAt true walFilesRH …` over `wal.ValidSnapshotEntries.specFilesAt_H`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.BootFirstHard
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackendRestartAt
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.ValidSnapshotEntriesTornFresh
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapWalDirWriteable
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.Unsaved
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestartSnaps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestartWalProbe
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Net

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section files
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A first start's (or crash restart's) files, nothing purged, at a hard stop** (exclusive): `walFilesRT`'s rows
and the incarnation's witness `walDecStopI` (persistent), which refutes its being torn. -/
def walFilesRH (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ (i : Nat) (d : WalDur), WalFs.walDiskAtI a.dir i d ∗ WalFs.walNamed a.dir i ∗
    WalFs.walUnlockedTok ∗ Fs.osCallPerm (Fs.callKey a.R a.dir) (1 : Qp).half ∗
    ⌜walFilesFactsC id cid σ Hs d ∧ d.cut = 0 ∧ d.pur = 0⌝ ∗ WalFs.walDecStopI a.dir i)

/-- **At the files' base pair, with the witness** (`walFilesRT_walFilesSnapT`'s twin). -/
theorem walFilesRH_snapTH (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) :
    walFilesRH a id cid σ Hs ⊢ walFilesSnapTH true a id cid σ Hs (basePair σ) := by
  unfold walFilesRH walFilesSnapTH
  iintro ⟨%i, %d, Hd, Hn, Hu, Hc, %hf, #Hw⟩
  obtain ⟨hfc, hcut, hpur⟩ := hf
  iexists i, d
  iframe Hd Hn Hu Hc
  isplitr
  · ipureintro; exact ⟨hfc, hcut, hpur⟩
  isplitr
  · ileft
    ipureintro
    cases hs : walNewestPair (walValidSnaps (d.H.map WalOpG.toM) d.cut) with
    | none =>
      exfalso
      rw [walNewestPair_none, hcut] at hs
      simp [walValidSnaps] at hs
    | some s =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := hfc
      have hb := walFilesFacts_base_cut0 (s := s) ⟨h1, h2, h3, h4, h5, h6, h7, h8, hs.symm⟩ hcut
      have hs' : s = basePair σ := by
        unfold basePair; rw [hb]
      rw [hs']
  simp only [↓reduceIte]
  ileft
  iexact Hw

end files

section vse
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`ValidSnapshotEntries` on the hard-stopped files** (`specFilesAt` at `nt`, the form `walFilesRH`, no torn input
or revival): as `specFilesR_of_spec`, the torn disjunct refuted by the witness (`WalFs.walTornI_not_hard`). -/
theorem wal.ValidSnapshotEntries.specFilesAt_H
    (hVSE : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF]
      [go.BasicIntoValInj], wal.ValidSnapshotEntries.spec (GF := GF) walSrvMr) :
    wal.ValidSnapshotEntries.specFilesAt (GF := GF) (hG := hG) true (fun _ => walFilesRH) walFilesTorn
      (fun _ => iprop(True)) (fun _ => iprop(False)) := by
  intro _inj lg a id cid σ Hs qp dd beExist γA γB P bl be Q _ hia hca hpf
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro %Φ ⟨#Hpkg, Hzap, Hfiles, HQ, Harea, -, -⟩ HΦ
  iunfold walFilesRH at Hfiles
  icases Hfiles with ⟨%i, %d, Hdisk, #Hn, Htok, Hcp1, %hf, #Hw⟩
  iunfold walAreaHeld at Harea
  icases Harea with ⟨#Hao, Hpath, Hres, Hcp2, %har⟩
  icases Fs.osPathS_callKey a.R a.r _ a.jr $$ Hpath with ⟨Hpath, %hkc⟩
  have hkw : Fs.callKey a.R a.dir = Fs.callKey a.R a.r := by
    obtain ⟨-, hd⟩ := hia
    have := hkc go!"wal"
    unfold Fs.child at this
    rw [hd]; simpa [slashB, List.append_assoc] using this
  ihave Hcp1 := Fs.osCallPerm_congr _ hkw $$ Hcp1
  have hs := Fs.osCallPerm_split (L := hG.goose_localGS) (Fs.callKey a.R a.r) (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at hs
  ihave Hcp := hs.2 $$ [Hcp1 Hcp2]
  · iframe
  have hnm : NameOk go!"wal" := by unfold NameOk; decide
  iunfold WalFs.walDiskAtI at Hdisk
  ihave Hau := au_own (WalFs.walDirIsI a.dir i) (some d) (fun x => x) WalFs.walAuMask $$ Hdisk
  ihave Hau := au_frameComm _ _ _ (notCrashed (hC := hG.goose_localGS.goose_crashGS)) _ $$ Hau
  wp_apply (hVSE lg a.R a.jr a.r a.dir go!"wal" qp
      (fun o => iprop(⌜o = some d⌝ ∗ WalFs.walDirIsI a.dir i (some d))) i hia hnm hca hpf)
    $$ [Hzap Hpath Hres Hcp Htok Hau] as %sl %err ⟨Hpath, Hres, Hcp, Htok, %o, ⟨%ho, Hdisk⟩, Hr⟩
  · iframe; iframe #
  ihave ⟨Hcp1, Hcp2⟩ := hs.1 $$ Hcp
  ihave Hcp1 := Fs.osCallPerm_congr _ hkw.symm $$ Hcp1
  ihave Hdisk : WalFs.walDiskAtI a.dir i d $$ [Hdisk]
  · iunfold WalFs.walDiskAtI; iexact Hdisk
  ihave Hfiles : walFilesRH a id cid σ Hs $$ [Hdisk Htok Hcp1]
  · iunfold walFilesRH
    iexists i, d
    iframe; iframe #
    ipureintro; exact hf
  iapply HΦ
  isplitl [Hpath Hres Hcp2]
  · iunfold walAreaHeld
    iframe; iframe #
    try (ipureintro; exact har)
  iframe HQ
  icases Hr with (%hne | ⟨%d', %ps, %hd', #Hsl, Hs⟩)
  · ileft; iframe Hfiles; ipureintro; exact hne
  · rw [ho] at hd'
    cases hd'
    icases Hs with (Hs | ⟨#Ht, -⟩)
    rotate_left
    · iexfalso
      icases WalFs.walTornI_not_hard a.dir i $$ Ht with #Hnh
      iapply Hnh $$ Hw
    iright
    iexists ps, walValidSnaps (d.H.map WalOpG.toM) d.cut
    iframe Hsl Hs
    obtain ⟨hfc, hcut, hpur⟩ := hf
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := hfc
    cases hsn : walNewestPair (walValidSnaps (d.H.map WalOpG.toM) d.cut) with
    | none =>
      exfalso
      rw [walNewestPair_none, hcut] at hsn
      simp [walValidSnaps] at hsn
    | some s =>
      have hb := walFilesFacts_base_cut0 (s := s) ⟨h1, h2, h3, h4, h5, h6, h7, h8, hsn.symm⟩ hcut
      isplitr
      · ipureintro; intro he; rw [he] at hsn; cases hsn
      ileft
      iframe Hfiles
      ipureintro
      have hs' : s = basePair σ := by
        unfold basePair; rw [hb]
      rw [hs']

end vse

section path
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **The `haveWAL` path's input at a hard-stopped WAL** (`bootFirstG.haveBackend.law`'s `Fh`): `bootstrapBackend
.specRestartAt`'s pre at the form `walFilesRH` (the feature gate, `ETCD_VERIFY` off, the term fact, the directory
facts, the backend's name holding `D` at the meta keys `m0`, the stored pair, the files and the area's share, the
recovery's snapshot database, the caller's link and row), less what the law's own pre has. -/
def bootFirstG.hardFh (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cl : Cluster) (a : WalA GF)
    (id cid : w64) (σ : StorContents) (Hs : WalHist) (qp : Qp) (D : backend.Data) (m0 : MetaCI)
    (Ds : backend.Data) (ms : MetaCI) (R' : IProp GF) (Lk : TLink GF) (Ir : backend.BNames → IProp GF) :
    IProp GF :=
  iprop((⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
    ⌜EtcdVerifyOff (GF := GF)⌝ ∗ srvTermPos cl ∗
    ⌜a.dir = cfg.DedicatedWALDir' ∧ a.dir ≠ [] ∧ WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath a.r ∧
      Fs.PathFits a.dir ∧ (uint.Z m0.1 < uint.Z σ.base.index' → storage.snapOpensOk) ∧ (metaIs D m0 ∧ mvcc.svKeyOk D) ∧
      ms.1 = σ.base.index' ∧ (uint.Z m0.1 < uint.Z σ.base.index' → metaIs Ds ms ∧ mvcc.svKeyOk Ds)⌝ ∗
    backend.fileHolds (config.backendPathOf cfg.DataDir') D ∗
    (⌜m0.1 = W64 0⌝ ∨ □ srvCIPair cl m0.1 m0.2) ∗
    walFilesRH a id cid σ Hs ∗ walAreaHeld a qp ∗
    (⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗
      snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') σ.base.index') Ds R') ∗
    □ (⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗ ⌜ms.1 = W64 0⌝ ∨ □ srvCIPair cl ms.1 ms.2) ∗
    Lk.B ∗ (∀ γB : backend.BNames, Ir γB))

/-- **After `bootstrapBackend` and `IsDirWriteable` at a hard-stopped WAL** (`haveBackend.law`'s `Fh1`,
`haveDirW.law`'s `Fh1`/`Fh2`): the area's share, the files with their witness, the record and its snapshot at the
files' base pair (the rest of the backend's post dropped: the path ends in `Fatal`). -/
def bootFirstG.hardFh1 (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) (qp : Qp) (bkl : Loc) :
    IProp GF :=
  iprop(walAreaHeld a qp ∗ walFilesRH a id cid σ Hs ∗
    ∃ (bk : bootstrappedBackend) (co : Option CSC), bkl ↦ bk ∗
      ownSnapCC bk.snapshot' (DFrac.own 1) ⟨none, some ⟨co, some σ.base.index', some σ.base.term', []⟩, []⟩)

/-- **`bootstrapBackend(cfg, true)` at a hard-stopped WAL** (see the file header). -/
theorem bootFirstG.haveBackend_hard
    (hBB : bootstrapBackend.specRestartAt (GF := GF) (hG := hG) true walFilesRH (fun _ => iprop(True))
      (fun _ => iprop(False)))
    [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (N : Nat) (cl : Cluster) (a : WalA GF) (id cid : w64)
    (σ : StorContents) (Hs : WalHist) (qp : Qp) (D : backend.Data) (m0 : MetaCI) (Ds : backend.Data) (ms : MetaCI)
    (R' : IProp GF) (Lk : TLink GF) (Ir : backend.BNames → IProp GF)
    (h1 : cfg.DataDir'.length < 2 ^ 60) (h2 : bootCfgOk cfg) (h3 : N + 7 + bootWB ≤ backend.wbInit)
    (h4 : storage.dbOpensOk) :
    bootFirstG.haveBackend.law (GF := GF) (hG := hG) cfg
      (bootFirstG.hardFh cfg cl a id cid σ Hs qp D m0 Ds ms R' Lk Ir) (bootFirstG.hardFh1 a id cid σ Hs qp) := by
  iintro %Φ ⟨#Hpkg, #Hzlg, Hh⟩ HΦ
  iunfold bootFirstG.hardFh at Hh
  icases Hh with ⟨Hfg, #Hvoff, #Htp, %hprem, Hfile, #Hpr0, Hfiles, Harea, HRS, #HRSp, HLB, HIr⟩
  ihave HQt : iprop(∀ γB : backend.BNames, (iprop(True) : IProp GF)) $$ []
  · iintro %_; itrivial
  wp_apply (hBB cfg N cl a id cid σ Hs qp D m0 Ds ms R' iprop(True) Lk Ir (fun _ _ => iprop(True)) h1 h2 h3 h4
      (fun h => nomatch h) bootQMono_true)
    $$ [Hfg Hfile Hfiles Harea HRS HLB HIr HQt] as %bkl %err Hr
  · iframe Hfg Hfile Hfiles Harea HRS HLB HIr HQt; try iframe #
    isplitr
    · ipureintro; exact hprem
    isplitr
    · iintro !>; itrivial
    iintro %j %_ Hf
    iexfalso; iexact Hf
  iapply HΦ
  icases Hr with (%he | ⟨%he, Harea, Hfiles, -, %bk, %γA, %cil, %d, %Dn, Hbk, -, ⟨%co, Hsn⟩, -⟩ |
    ⟨%hf, -⟩)
  · ileft; ipureintro; exact he
  · iright
    isplitr
    · ipureintro; exact he
    iunfold bootFirstG.hardFh1
    iframe Harea Hfiles
    iexists bk, co
    iframe Hbk Hsn
  · exact hf.elim

/-- **`IsDirWriteable(cfg.WALDir())` at a hard-stopped WAL**: the incarnation and its witness kept. -/
theorem bootFirstG.haveDirW_hard (hDW : bootstrapWalDirWriteable.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) (id cid : w64) (σ : StorContents)
    (Hs : WalHist) (qp : Qp) (hD : a.dir = cfg.DedicatedWALDir') :
    bootFirstG.haveDirW.law (GF := GF) (hG := hG) cfg (bootFirstG.hardFh1 a id cid σ Hs qp)
      (bootFirstG.hardFh1 a id cid σ Hs qp) := by
  intro bkl
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  rw [← hD]
  iintro %Φ ⟨#Hpkg, Hh⟩ HΦ
  iunfold bootFirstG.hardFh1 at Hh
  icases Hh with ⟨Harea, Hfiles, Hrest⟩
  iunfold walFilesRH at Hfiles
  icases Hfiles with ⟨%i, %d, Hd, #Hn, Hu, Hc, %hf, #Hw⟩
  wp_apply (hDW a i d qp) $$ [Hd Hu Hc Harea] as %err ⟨#He, ⟨Hd, -, Hu, Hc⟩, Harea⟩
  · iframe Hd Hu Hc Harea; try iframe #
  iapply HΦ
  iframe He
  iunfold bootFirstG.hardFh1
  iframe Harea Hrest
  iunfold walFilesRH
  iexists i, d
  iframe Hd Hn Hu Hc Hw
  ipureintro; exact hf

/-- **`bootstrapWALFromSnapshot` at a hard-stopped WAL does not return** (`bootFirstG.haveTorn_hard` at the input
`hardFh1` gives: its snapshot at the files' base pair, `walFilesRH_snapTH`). -/
theorem bootFirstG.haveTorn_hardH [inj : go.BasicIntoValInj] (hOpen : openWALFromSnapshot.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) (id cid : w64)
    (σ : StorContents) (Hs : WalHist) (qp : Qp)
    (hU : cfg.UnsafeNoFsync' = false) (hD : a.dir = cfg.DedicatedWALDir') (hN : a.dir ≠ [])
    (hA : WalFs.InArea a.r a.dir go!"wal") (hC : cleanAbsPath a.r) (hP : Fs.PathFits a.dir) :
    bootFirstG.haveTorn.law (GF := GF) (hG := hG) cfg (bootFirstG.hardFh1 a id cid σ Hs qp) := by
  intro bkl
  iintro %Φ ⟨#Hpkg, #Hlg, Hh⟩ HΦ
  iunfold bootFirstG.hardFh1 at Hh
  icases Hh with ⟨Harea, Hfiles, %bk, %co, Hbk, Hsn⟩
  ihave Hfiles := walFilesRH_snapTH a id cid σ Hs $$ Hfiles
  wp_apply (bootFirstG.haveTorn_hard hOpen cfg (DFrac.own 1) (DFrac.own 1) a id cid σ Hs qp hU hD hN hA hC hP bkl)
    $$ [Hbk Hsn Hfiles Harea] as %bw %err Hf
  · try iframe #
    iunfold bootFirstG.hardFh2
    iexists bk, (some ⟨none, some ⟨co, some σ.base.index', some σ.base.term', []⟩, []⟩)
    iframe Hbk Harea
    simp only [snapOptCC]
    iframe Hsn
    iExactEq Hfiles
    rfl
  iexfalso
  iexact Hf

/-- **The three `haveWAL` laws of `bootFirstG` at a hard-stopped WAL** (`bootstrap.wp_firstG`'s `hHB`, `hDW`, `hTorn`
at `Fh := hardFh …`, `Fh1 := Fh2 := hardFh1 …`). -/
theorem bootFirstG.haveWAL_hard [inj : go.BasicIntoValInj]
    (hBB : bootstrapBackend.specRestartAt (GF := GF) (hG := hG) true walFilesRH (fun _ => iprop(True))
      (fun _ => iprop(False)))
    (hDW : bootstrapWalDirWriteable.spec (GF := GF) (hG := hG))
    (hOpen : openWALFromSnapshot.spec (GF := GF) (hG := hG))
    [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (N : Nat) (cl : Cluster) (a : WalA GF) (id cid : w64)
    (σ : StorContents) (Hs : WalHist) (qp : Qp) (D : backend.Data) (m0 : MetaCI) (Ds : backend.Data) (ms : MetaCI)
    (R' : IProp GF) (Lk : TLink GF) (Ir : backend.BNames → IProp GF)
    (h1 : cfg.DataDir'.length < 2 ^ 60) (h2 : bootCfgOk cfg) (h3 : N + 7 + bootWB ≤ backend.wbInit)
    (h4 : storage.dbOpensOk)
    (hU : cfg.UnsafeNoFsync' = false) (hD : a.dir = cfg.DedicatedWALDir') (hN : a.dir ≠ [])
    (hA : WalFs.InArea a.r a.dir go!"wal") (hC : cleanAbsPath a.r) (hP : Fs.PathFits a.dir) :
    bootFirstG.haveBackend.law (GF := GF) (hG := hG) cfg
        (bootFirstG.hardFh cfg cl a id cid σ Hs qp D m0 Ds ms R' Lk Ir) (bootFirstG.hardFh1 a id cid σ Hs qp) ∧
      bootFirstG.haveDirW.law (GF := GF) (hG := hG) cfg (bootFirstG.hardFh1 a id cid σ Hs qp)
        (bootFirstG.hardFh1 a id cid σ Hs qp) ∧
      bootFirstG.haveTorn.law (GF := GF) (hG := hG) cfg (bootFirstG.hardFh1 a id cid σ Hs qp) :=
  ⟨bootFirstG.haveBackend_hard hBB cfg N cl a id cid σ Hs qp D m0 Ds ms R' Lk Ir h1 h2 h3 h4,
   bootFirstG.haveDirW_hard hDW cfg a id cid σ Hs qp hD,
   bootFirstG.haveTorn_hardH hOpen cfg a id cid σ Hs qp hU hD hN hA hC hP⟩

end path

section torn
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- (D1e) **The torn files carry the hard path's witness at every pair** (`walFilesSnapTH true`'s witness is
`walDecStopI ∨ walTornI`, coordinator-E #84 7592991592). -/
theorem walFilesTorn_snapTH (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) (s : w64 × w64) :
    walFilesTorn a id cid σ Hs ⊢ walFilesSnapTH true a id cid σ Hs s := by
  unfold walFilesTorn walFilesSnapTH
  iintro ⟨%i, %d, Hd, Hn, Hu, Hc, %hf, #Ht⟩
  iexists i, d
  iframe Hd Hn Hu Hc
  isplitr
  · ipureintro; exact hf
  isplitr
  · iright; iexact Ht
  simp only [↓reduceIte]
  iright
  iexact Ht

/-- (D1e) **The `haveWAL` path's input at a torn WAL** (`bootFirstG.haveBackend.law`'s `Fh`): `hardFh` with the torn
files (`walFilesTorn`) and `bootstrapBackend.specRestartAt false`'s own inputs: the member's snapshot directory's bare
handle (`snapDirInvB`, the torn law's input), the revival's resource `Rk` and its take at the token `snapSaved γd`. -/
def bootFirstG.tornFh (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cl : Cluster) (a : WalA GF)
    (id cid : w64) (σ : StorContents) (Hs : WalHist) (qp : Qp) (D : backend.Data) (m0 : MetaCI)
    (Ds : backend.Data) (ms : MetaCI) (R' : IProp GF) (Lk : TLink GF) (Ir : backend.BNames → IProp GF)
    (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF) (Rk : IProp GF) :
    IProp GF :=
  iprop((⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
    ⌜EtcdVerifyOff (GF := GF)⌝ ∗ srvTermPos cl ∗
    ⌜a.dir = cfg.DedicatedWALDir' ∧ a.dir ≠ [] ∧ WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath a.r ∧
      Fs.PathFits a.dir ∧ (uint.Z m0.1 < uint.Z σ.base.index' → storage.snapOpensOk) ∧ (metaIs D m0 ∧ mvcc.svKeyOk D) ∧
      ms.1 = σ.base.index' ∧ (uint.Z m0.1 < uint.Z σ.base.index' → metaIs Ds ms ∧ mvcc.svKeyOk Ds)⌝ ∗
    backend.fileHolds (config.backendPathOf cfg.DataDir') D ∗
    (⌜m0.1 = W64 0⌝ ∨ □ srvCIPair cl m0.1 m0.2) ∗
    walFilesTorn a id cid σ Hs ∗ walAreaHeld a qp ∗
    (⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗
      snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') σ.base.index') Ds R') ∗
    □ (⌜uint.Z m0.1 < uint.Z σ.base.index'⌝ -∗ ⌜ms.1 = W64 0⌝ ∨ □ srvCIPair cl ms.1 ms.2) ∗
    □ snapDirInvB (config.snapDirOf cfg.DataDir') γd img Rm ∗ Rk ∗
    (∀ j : w64, ⌜uint.Z m0.1 < uint.Z j ∧ uint.Z σ.base.index' < uint.Z j⌝ -∗ snapSaved γd j -∗ Rk -∗ £ 1 -∗
      |NC={⊤}=> ∃ (Dj : backend.Data) (Rj : IProp GF),
        snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') j) Dj Rj ∗
        ⌜metaIs Dj (j, metaTermOf Dj) ∧ mvcc.svKeyOk Dj⌝ ∗ (⌜j = W64 0⌝ ∨ □ srvCIPair cl j (metaTermOf Dj))) ∗
    Lk.B ∗ (∀ γB : backend.BNames, Ir γB))

/-- (D1e) **After `bootstrapBackend` and `IsDirWriteable` at a torn WAL**: the area's share, the torn files, the record
and its snapshot at some pair (the files' base, or a revived pair above it). -/
def bootFirstG.tornFh1 (a : WalA GF) (id cid : w64) (σ : StorContents) (Hs : WalHist) (qp : Qp) (bkl : Loc) :
    IProp GF :=
  iprop(walAreaHeld a qp ∗ walFilesTorn a id cid σ Hs ∗
    ∃ (bk : bootstrappedBackend) (co : Option CSC) (s : w64 × w64), bkl ↦ bk ∗
      ownSnapCC bk.snapshot' (DFrac.own 1) ⟨none, some ⟨co, some s.1, some s.2, []⟩, []⟩)

/-- (D1e) **`bootstrapBackend(cfg, true)` at a torn WAL** (`specRestartAt false walFilesTorn`): an error, or the torn
files and the record at the base pair or a revived pair. -/
theorem bootFirstG.haveBackend_torn
    (hBBT : ∀ (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF),
      bootstrapBackend.specRestartAt (GF := GF) (hG := hG) false walFilesTorn
        (fun dd => snapDirInvB (config.snapDirOf dd) γd img Rm) (snapSaved γd))
    [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (N : Nat) (cl : Cluster) (a : WalA GF) (id cid : w64)
    (σ : StorContents) (Hs : WalHist) (qp : Qp) (D : backend.Data) (m0 : MetaCI) (Ds : backend.Data) (ms : MetaCI)
    (R' : IProp GF) (Lk : TLink GF) (Ir : backend.BNames → IProp GF)
    (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF) (Rk : IProp GF)
    (h1 : cfg.DataDir'.length < 2 ^ 60) (h2 : bootCfgOk cfg) (h3 : N + 7 + bootWB ≤ backend.wbInit)
    (h4 : storage.dbOpensOk)
    (hDne : D ≠ ∅) (hWd : cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir') (hso : storage.snapOpensOk) :
    bootFirstG.haveBackend.law (GF := GF) (hG := hG) cfg
      (bootFirstG.tornFh cfg cl a id cid σ Hs qp D m0 Ds ms R' Lk Ir γd img Rm Rk)
      (bootFirstG.tornFh1 a id cid σ Hs qp) := by
  iintro %Φ ⟨#Hpkg, #Hzlg, Hh⟩ HΦ
  iunfold bootFirstG.tornFh at Hh
  icases Hh with ⟨Hfg, #Hvoff, #Htp, %hprem, Hfile, #Hpr0, Hfiles, Harea, HRS, #HRSp, #Hph, HRk, Hrev, HLB, HIr⟩
  ihave HQt : iprop(∀ γB : backend.BNames, (iprop(True) : IProp GF)) $$ []
  · iintro %_; itrivial
  wp_apply (hBBT γd img Rm cfg N cl a id cid σ Hs qp D m0 Ds ms R' Rk Lk Ir (fun _ _ => iprop(True)) h1 h2 h3 h4
      (fun _ => ⟨hDne, hWd, hso⟩) bootQMono_true)
    $$ [Hfg Hfile Hfiles Harea HRS HLB HIr HRk Hrev HQt] as %bkl %err Hr
  · iframe Hfg Hfile Hfiles Harea HRS HLB HIr HRk Hrev HQt; try iframe #
    ipureintro; exact hprem
  iapply HΦ
  icases Hr with (%he | ⟨%he, Harea, Hfiles, -, %bk, %γA, %cil, %d, %Dn, Hbk, -, ⟨%co, Hsn⟩, -⟩ |
    ⟨%he, Harea, Hfiles, %bk, %s, Hbk, -, %co, Hsn⟩)
  · ileft; ipureintro; exact he
  · iright
    isplitr
    · ipureintro; exact he
    iunfold bootFirstG.tornFh1
    iframe Harea Hfiles
    iexists bk, co, (σ.base.index', σ.base.term')
    iframe Hbk Hsn
  · iright
    isplitr
    · ipureintro; exact he
    iunfold bootFirstG.tornFh1
    iframe Harea Hfiles
    iexists bk, co, s
    iframe Hbk Hsn

/-- (D1e) **`IsDirWriteable(cfg.WALDir())` at a torn WAL** (`bootstrapWalDirWriteable.specAt_Torn`). -/
theorem bootFirstG.haveDirW_torn (hDW : bootstrapWalDirWriteable.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) (id cid : w64) (σ : StorContents)
    (Hs : WalHist) (qp : Qp) (hD : a.dir = cfg.DedicatedWALDir') :
    bootFirstG.haveDirW.law (GF := GF) (hG := hG) cfg (bootFirstG.tornFh1 a id cid σ Hs qp)
      (bootFirstG.tornFh1 a id cid σ Hs qp) := by
  intro bkl
  rw [← hD]
  iintro %Φ ⟨#Hpkg, Hh⟩ HΦ
  iunfold bootFirstG.tornFh1 at Hh
  icases Hh with ⟨Harea, Hfiles, Hrest⟩
  wp_apply (bootstrapWalDirWriteable.specAt_Torn hDW a id cid σ Hs qp) $$ [Hfiles Harea]
    as %err ⟨#He, Hfiles, Harea⟩
  · iframe Hfiles Harea; try iframe #
  iapply HΦ
  iframe He
  iunfold bootFirstG.tornFh1
  iframe Harea Hfiles Hrest

/-- (D1e) **`bootstrapWALFromSnapshot` at a torn WAL does not return** (`bootFirstG.haveTorn_hard` at the torn witness,
`walFilesTorn_snapTH`, whatever the record's pair). -/
theorem bootFirstG.haveTorn_torn [inj : go.BasicIntoValInj] (hOpen : openWALFromSnapshot.spec (GF := GF) (hG := hG))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (a : WalA GF) (id cid : w64)
    (σ : StorContents) (Hs : WalHist) (qp : Qp)
    (hU : cfg.UnsafeNoFsync' = false) (hD : a.dir = cfg.DedicatedWALDir') (hN : a.dir ≠ [])
    (hA : WalFs.InArea a.r a.dir go!"wal") (hC : cleanAbsPath a.r) (hP : Fs.PathFits a.dir) :
    bootFirstG.haveTorn.law (GF := GF) (hG := hG) cfg (bootFirstG.tornFh1 a id cid σ Hs qp) := by
  intro bkl
  iintro %Φ ⟨#Hpkg, #Hlg, Hh⟩ HΦ
  iunfold bootFirstG.tornFh1 at Hh
  icases Hh with ⟨Harea, Hfiles, %bk, %co, %s, Hbk, Hsn⟩
  wp_apply (bootFirstG.haveTorn_hard hOpen cfg (DFrac.own 1) (DFrac.own 1) a id cid σ Hs qp hU hD hN hA hC hP bkl)
    $$ [Hbk Hsn Hfiles Harea] as %bw %err Hf
  · try iframe #
    iunfold bootFirstG.hardFh2
    iexists bk, (some ⟨none, some ⟨co, some s.1, some s.2, []⟩, []⟩)
    iframe Hbk Harea
    simp only [snapOptCC]
    iframe Hsn
    iapply (walFilesTorn_snapTH a id cid σ Hs)
    iexact Hfiles
  iexfalso
  iexact Hf

/-- (D1e) **The three `haveWAL` laws of `bootFirstG` at a torn WAL** (case (D)'s `walFilesTorn` arm of
`wal.Unsaved.wp_tornA2`): at `Fh := tornFh …`, `Fh1 := Fh2 := tornFh1 …`, over `bootstrapBackend.specRestartAt false
walFilesTorn` (the torn law's route), `bootstrapWalDirWriteable.spec` and `openWALFromSnapshot.spec` (at `hard`, the
witness `walTornI`). -/
theorem bootFirstG.haveWAL_tornA [inj : go.BasicIntoValInj]
    (hBBT : ∀ (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF),
      bootstrapBackend.specRestartAt (GF := GF) (hG := hG) false walFilesTorn
        (fun dd => snapDirInvB (config.snapDirOf dd) γd img Rm) (snapSaved γd))
    (hDW : bootstrapWalDirWriteable.spec (GF := GF) (hG := hG))
    (hOpen : openWALFromSnapshot.spec (GF := GF) (hG := hG))
    [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (N : Nat) (cl : Cluster) (a : WalA GF) (id cid : w64)
    (σ : StorContents) (Hs : WalHist) (qp : Qp) (D : backend.Data) (m0 : MetaCI) (Ds : backend.Data) (ms : MetaCI)
    (R' : IProp GF) (Lk : TLink GF) (Ir : backend.BNames → IProp GF)
    (γd : GName) (img : w64 → backend.Data → IProp GF) (Rm : w64 → IProp GF) (Rk : IProp GF)
    (h1 : cfg.DataDir'.length < 2 ^ 60) (h2 : bootCfgOk cfg) (h3 : N + 7 + bootWB ≤ backend.wbInit)
    (h4 : storage.dbOpensOk)
    (hDne : D ≠ ∅) (hWd : cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir') (hso : storage.snapOpensOk)
    (hU : cfg.UnsafeNoFsync' = false) (hD : a.dir = cfg.DedicatedWALDir') (hN : a.dir ≠ [])
    (hA : WalFs.InArea a.r a.dir go!"wal") (hC : cleanAbsPath a.r) (hP : Fs.PathFits a.dir) :
    bootFirstG.haveBackend.law (GF := GF) (hG := hG) cfg
        (bootFirstG.tornFh cfg cl a id cid σ Hs qp D m0 Ds ms R' Lk Ir γd img Rm Rk)
        (bootFirstG.tornFh1 a id cid σ Hs qp) ∧
      bootFirstG.haveDirW.law (GF := GF) (hG := hG) cfg (bootFirstG.tornFh1 a id cid σ Hs qp)
        (bootFirstG.tornFh1 a id cid σ Hs qp) ∧
      bootFirstG.haveTorn.law (GF := GF) (hG := hG) cfg (bootFirstG.tornFh1 a id cid σ Hs qp) :=
  ⟨bootFirstG.haveBackend_torn hBBT cfg N cl a id cid σ Hs qp D m0 Ds ms R' Lk Ir γd img Rm Rk h1 h2 h3 h4
      hDne hWd hso,
   bootFirstG.haveDirW_torn hDW cfg a id cid σ Hs qp hD,
   bootFirstG.haveTorn_torn hOpen cfg a id cid σ Hs qp hU hD hN hA hC hP⟩

end torn

section torn0
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- (t0) **No index is below `Create`'s base index** (`walFresh`'s is `0`). -/
theorem walFresh_base_not_lt (x : w64) : ¬ (uint.Z x < uint.Z walFresh.base.index') := by
  show ¬ (uint.Z x < uint.Z (W64 0))
  word

/-- (t0, F12 (D1), coordinator-E #84 7594618493) **The `haveWAL` path's input at a first start's torn WAL** (case (D),
`bootFirstG.haveBackend.law`'s `Fh`): `bootstrapBackend.specRestartAt true`'s pre at `Create`'s contents (`walFresh`,
history `[]`) and the form `walFilesTornF` (the torn files and `snapNoDbs`, `ValidSnapshotEntriesTornFresh.lean`): the
feature gate, `ETCD_VERIFY` off, the term fact, the directory facts, the backend's name holding `D` (a database, or no
file and `D = ∅`) at the meta keys `m0`, its stored pair `0` or committed, the torn files, `snapNoDbs`, the area's share,
the caller's link and row. No snapshot directory, revival, `D ≠ ∅` or `storage.snapOpensOk`: at base index `0` the
recovery is never taken. -/
def bootFirstG.tornFh0 (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cl : Cluster) (a : WalA GF)
    (id cid : w64) (qp : Qp) (D : backend.Data) (m0 : MetaCI) (Lk : TLink GF)
    (Ir : backend.BNames → IProp GF) : IProp GF :=
  iprop((⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
    ⌜EtcdVerifyOff (GF := GF)⌝ ∗ srvTermPos cl ∗
    ⌜a.dir = cfg.DedicatedWALDir' ∧ a.dir ≠ [] ∧ WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath a.r ∧
      Fs.PathFits a.dir ∧ metaIs D m0 ∧ mvcc.svKeyOk D⌝ ∗
    backend.fileHolds (config.backendPathOf cfg.DataDir') D ∗
    (⌜m0.1 = W64 0⌝ ∨ □ srvCIPair cl m0.1 m0.2) ∗
    walFilesTorn a id cid walFresh [] ∗ snapNoDbs a ∗ walAreaHeld a qp ∗
    Lk.B ∗ (∀ γB : backend.BNames, Ir γB))

/-- (t0) **`bootstrapBackend(cfg, true)` at a first start's torn WAL** (`specRestartAt true walFilesTornF`): an error, or
the torn files and the record at the files' base pair. -/
theorem bootFirstG.haveBackend_torn0
    (hBB : bootstrapBackend.specRestartAt (GF := GF) (hG := hG) true walFilesTornF (fun _ => iprop(True))
      (fun _ => iprop(False)))
    [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (N : Nat) (cl : Cluster) (a : WalA GF) (id cid : w64)
    (qp : Qp) (D : backend.Data) (m0 : MetaCI) (Lk : TLink GF) (Ir : backend.BNames → IProp GF)
    (h1 : cfg.DataDir'.length < 2 ^ 60) (h2 : bootCfgOk cfg) (h3 : N + 7 + bootWB ≤ backend.wbInit)
    (h4 : storage.dbOpensOk) :
    bootFirstG.haveBackend.law (GF := GF) (hG := hG) cfg
      (bootFirstG.tornFh0 cfg cl a id cid qp D m0 Lk Ir) (bootFirstG.tornFh1 a id cid walFresh [] qp) := by
  iintro %Φ ⟨#Hpkg, #Hzlg, Hh⟩ HΦ
  iunfold bootFirstG.tornFh0 at Hh
  icases Hh with ⟨Hfg, #Hvoff, #Htp, %hprem, Hfile, #Hpr0, Hfiles, Hno, Harea, HLB, HIr⟩
  obtain ⟨hd, hn, hA, hC, hP, hm⟩ := hprem
  ihave Hfiles : walFilesTornF a id cid walFresh [] $$ [Hfiles Hno]
  · iunfold walFilesTornF
    iframe Hfiles Hno
    ipureintro; exact ⟨rfl, rfl⟩
  ihave HQt : iprop(∀ γB : backend.BNames, (iprop(True) : IProp GF)) $$ []
  · iintro %_; itrivial
  wp_apply (hBB cfg N cl a id cid walFresh [] qp D m0 ∅ (walFresh.base.index', W64 0) iprop(True) iprop(True)
      Lk Ir (fun _ _ => iprop(True)) h1 h2 h3 h4 (fun h => nomatch h) bootQMono_true)
    $$ [Hfg Hfile Hfiles Harea HLB HIr HQt] as %bkl %err Hr
  · iframe Hfg Hfile Hfiles Harea HLB HIr HQt; try iframe #
    isplitr
    · ipureintro
      exact ⟨hd, hn, hA, hC, hP, fun h => (walFresh_base_not_lt _ h).elim, hm, rfl,
        fun h => (walFresh_base_not_lt _ h).elim⟩
    isplitr
    · iintro %h; exact (walFresh_base_not_lt _ h).elim
    isplitr
    · iintro !> %h; exact (walFresh_base_not_lt _ h).elim
    isplitr
    · iintro !>; itrivial
    iintro %j %_ Hf
    iexfalso; iexact Hf
  iapply HΦ
  icases Hr with (%he | ⟨%he, Harea, Hfiles, -, %bk, %γA, %cil, %d, %Dn, Hbk, -, ⟨%co, Hsn⟩, -⟩ |
    ⟨%hf, -⟩)
  · ileft; ipureintro; exact he
  · iright
    isplitr
    · ipureintro; exact he
    iunfold walFilesTornF at Hfiles
    icases Hfiles with ⟨Hfiles, -, -⟩
    iunfold bootFirstG.tornFh1
    iframe Harea Hfiles
    iexists bk, co, (W64 0, W64 0)
    iframe Hbk
    iExactEq Hsn
    rfl
  · simp at hf

/-- (t0, F12 (D1), coordinator-E #84 7594618493) **The three `haveWAL` laws of `bootFirstG` at a first start's torn WAL**
(case (D)'s `walFilesTorn` arm of `wal.Unsaved.wp_tornA2`, at a first start): at `Fh := tornFh0 …`,
`Fh1 := Fh2 := tornFh1 … walFresh [] …`, over `bootstrapBackend.specRestartAt true walFilesTornF` (whose
`ValidSnapshotEntries` is the `?` law `wal.ValidSnapshotEntries.tornFreshLaw`), `bootstrapWalDirWriteable.spec` and
`openWALFromSnapshot.spec` (at `hard`, the witness `walTornI`). -/
theorem bootFirstG.haveWAL_tornA0 [inj : go.BasicIntoValInj]
    (hBB : bootstrapBackend.specRestartAt (GF := GF) (hG := hG) true walFilesTornF (fun _ => iprop(True))
      (fun _ => iprop(False)))
    (hDW : bootstrapWalDirWriteable.spec (GF := GF) (hG := hG))
    (hOpen : openWALFromSnapshot.spec (GF := GF) (hG := hG))
    [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (N : Nat) (cl : Cluster) (a : WalA GF) (id cid : w64)
    (qp : Qp) (D : backend.Data) (m0 : MetaCI) (Lk : TLink GF) (Ir : backend.BNames → IProp GF)
    (h1 : cfg.DataDir'.length < 2 ^ 60) (h2 : bootCfgOk cfg) (h3 : N + 7 + bootWB ≤ backend.wbInit)
    (h4 : storage.dbOpensOk)
    (hU : cfg.UnsafeNoFsync' = false) (hD : a.dir = cfg.DedicatedWALDir') (hN : a.dir ≠ [])
    (hA : WalFs.InArea a.r a.dir go!"wal") (hC : cleanAbsPath a.r) (hP : Fs.PathFits a.dir) :
    bootFirstG.haveBackend.law (GF := GF) (hG := hG) cfg
        (bootFirstG.tornFh0 cfg cl a id cid qp D m0 Lk Ir) (bootFirstG.tornFh1 a id cid walFresh [] qp) ∧
      bootFirstG.haveDirW.law (GF := GF) (hG := hG) cfg (bootFirstG.tornFh1 a id cid walFresh [] qp)
        (bootFirstG.tornFh1 a id cid walFresh [] qp) ∧
      bootFirstG.haveTorn.law (GF := GF) (hG := hG) cfg (bootFirstG.tornFh1 a id cid walFresh [] qp) :=
  ⟨bootFirstG.haveBackend_torn0 hBB cfg N cl a id cid qp D m0 Lk Ir h1 h2 h3 h4,
   bootFirstG.haveDirW_torn hDW cfg a id cid walFresh [] qp hD,
   bootFirstG.haveTorn_torn hOpen cfg a id cid walFresh [] qp hU hD hN hA hC hP⟩

end torn0

section unsaved
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- **Case (D)'s area, split** (`walAreaTornA`, `BootLeft.lean`): the area's whole share (`walAreaHeld … 1`, at the
WAL directory's length bound `hP`), the root's durability and the crash token, and the files. -/
theorem walAreaTornA_split (a : WalA GF) (dir : GoString) (hP : Fs.PathFits a.dir) :
    walAreaTornA a dir ⊢
      ⌜a.dir = dir⌝ ∗ walAreaHeld a 1 ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
         iprop(WalFs.dirDurable a.r ∗ WalFs.walCrashTok)) ∗
        ∃ (id cid : w64), walFilesRT a id cid walFresh [] := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  unfold walAreaTornA walAreaHeld
  iintro ⟨%hp, ⟨#Hao, Hdd, Hpath, Hres, Hcp, Htok⟩, Hf⟩
  obtain ⟨hd, hia, hca, -⟩ := hp
  isplitr
  · ipureintro; exact hd
  iframe Hpath Hres Hcp Hdd Htok Hf Hao
  ipureintro; exact ⟨hia, hca, hP⟩

/-- **`Unsaved(lg, a.dir)` on a blank WAL's files, nothing purged** (`walFilesRT` at an empty history, as case (D)'s
`walAreaTornA` holds them): `(true, nil)` with the files back; or another answer, with the files carrying the pin's
witness (`walFilesRH`: a hard stop; `walFilesTorn`: a crash-recorded tear), or with the file system failed on the
WAL directory. The share is back in every case. From `wal.Unsaved.spec`'s F12 clause (no clean token). -/
theorem wal.Unsaved.wp_blankRH
    (hUn : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.Unsaved.spec (GF := GF) walSrvMr)
    [go.BasicIntoValInj] (lg : Loc) (a : WalA GF) (id cid : w64) (σ : StorContents) (qp : Qp)
    (hia : WalFs.InArea a.r a.dir go!"wal") (hca : cleanAbsPath a.r) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
        walFilesRT a id cid σ [] ∗ walAreaHeld a qp }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Unsaved)) (Val #lg)) (Val #a.dir))
    {{ (b : Bool) (err : GoInterface), RET (PairV #b #err); walAreaHeld a qp ∗
        ((⌜b = true ∧ err = GoInterface.nil⌝ ∗ walFilesRT a id cid σ []) ∨
         (⌜b = false ∨ err ≠ GoInterface.nil⌝ ∗
           (walFilesRH a id cid σ [] ∨ walFilesTorn a id cid σ [] ∨
            ⌜¬ (letI := a.ext; Fs.FsNoErrOn (fun p => p = a.dir ∨ IsUnder a.dir p))⌝ ∗
              walFilesRT a id cid σ []))) }} := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro %Φ ⟨#Hpkg, #Hzap, Hfiles, Harea⟩ HΦ
  iunfold walFilesRT at Hfiles
  icases Hfiles with ⟨%i, %d, Hdisk, #Hn, Htok, Hcp1, %hf⟩
  iunfold walAreaHeld at Harea
  icases Harea with ⟨#Hao, Hpath, Hres, Hcp2, %har⟩
  icases Fs.osPathS_callKey a.R a.r _ a.jr $$ Hpath with ⟨Hpath, %hkc⟩
  have hkw := walArea_callKey_dir a hia hkc
  ihave Hcp1 := Fs.osCallPerm_congr _ hkw $$ Hcp1
  have hs := Fs.osCallPerm_split (L := hG.goose_localGS) (Fs.callKey a.R a.r) (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at hs
  ihave Hcp := hs.2 $$ [Hcp1 Hcp2]
  · iframe
  have hnm : NameOk go!"wal" := by unfold NameOk; decide
  iunfold WalFs.walDiskAtI at Hdisk
  ihave Hau := au_own (WalFs.walDirIsI a.dir i) (some d) (fun x => x) WalFs.walAuMask $$ Hdisk
  ihave Hau := au_frameComm _ _ _ (notCrashed (hC := hG.goose_localGS.goose_crashGS)) _ $$ Hau
  wp_apply (hUn lg a.R a.jr a.r a.dir go!"wal" qp
      (fun o => iprop(⌜o = some d⌝ ∗ WalFs.walDirIsI a.dir i (some d))) i false hia hnm hca a.fits)
    $$ [Hpath Hres Hcp Htok Hau] as %b %err ⟨Hpath, Hres, Hcp, Htok, %o, ⟨%ho, Hdisk⟩, -, -, Hd12, -⟩
  · iframe; iframe #
    simp only [Bool.false_eq_true, ↓reduceIte]; iempintro
  ihave ⟨Hcp1, Hcp2⟩ := hs.1 $$ Hcp
  ihave Hcp1 := Fs.osCallPerm_congr _ hkw.symm $$ Hcp1
  ihave Hdisk : WalFs.walDiskAtI a.dir i d $$ [Hdisk]
  · iunfold WalFs.walDiskAtI; iexact Hdisk
  iapply HΦ
  isplitl [Hpath Hres Hcp2]
  · iunfold walAreaHeld
    iframe; iframe #
    try (ipureintro; exact har)
  -- the files' history is empty: `walSrvHist d.H = []`
  have hH : d.H = [] := by
    obtain ⟨⟨h1, -⟩, -, -⟩ := hf
    unfold walSrvHist at h1
    simpa using h1
  by_cases hbt : b = true ∧ err = GoInterface.nil
  · ileft
    isplitr
    · ipureintro; exact hbt
    iunfold walFilesRT
    iexists i, d
    iframe Hdisk Hn Htok Hcp1
    ipureintro; exact hf
  iright
  have hbe : b = false ∨ err ≠ GoInterface.nil := by
    cases b <;> simp_all
  isplitr
  · ipureintro; exact hbe
  icases Hd12 with (%hno | #Ht | #Hw | %hfs)
  · exfalso
    exact hno ⟨hbe, d, ho, by rw [hH]; rfl, hf.2.1, hf.2.2⟩
  · iright; ileft
    iunfold walFilesTorn
    iexists i, d
    iframe Hdisk Hn Htok Hcp1 Ht
    ipureintro; exact hf
  · ileft
    iunfold walFilesRH
    iexists i, d
    iframe Hdisk Hn Htok Hcp1 Hw
    ipureintro; exact hf
  · iright; iright
    isplitr
    · ipureintro; exact hfs
    iunfold walFilesRT
    iexists i, d
    iframe Hdisk Hn Htok Hcp1
    ipureintro; exact hf

/-- **`Unsaved(lg, a.dir)` on case (D)'s area** (`walAreaTornA`, `BootLeft.lean`; `wal.Unsaved.wp_blankRH` over
`walAreaTornA_split`): `(true, nil)` with the area back; or another answer, with the area's whole share, the root's
durability and the crash token, and the files with the pin's witness (`walFilesRH`, the input `bootFirstG.hardFh`
takes) or torn (`walFilesTorn`), or the file system failed on the WAL directory. -/
theorem wal.Unsaved.wp_tornA
    (hUn : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.Unsaved.spec (GF := GF) walSrvMr)
    [go.BasicIntoValInj] (lg : Loc) (a : WalA GF) (hP : Fs.PathFits a.dir) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
        walAreaTornA a a.dir }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Unsaved)) (Val #lg)) (Val #a.dir))
    {{ (b : Bool) (err : GoInterface), RET (PairV #b #err);
        (⌜b = true ∧ err = GoInterface.nil⌝ ∗ walAreaTornA a a.dir) ∨
        (⌜b = false ∨ err ≠ GoInterface.nil⌝ ∗ walAreaHeld a 1 ∗
          (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
           iprop(WalFs.dirDurable a.r ∗ WalFs.walCrashTok)) ∗
          ∃ (id cid : w64), walFilesRH a id cid walFresh [] ∨ walFilesTorn a id cid walFresh [] ∨
            ⌜¬ (letI := a.ext; Fs.FsNoErrOn (fun p => p = a.dir ∨ IsUnder a.dir p))⌝ ∗
              walFilesRT a id cid walFresh []) }} := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro %Φ ⟨#Hpkg, #Hzap, Ht⟩ HΦ
  iunfold walAreaTornA at Ht
  icases Ht with ⟨%hp, ⟨#Hao, Hdd, Hpath, Hres, Hcp, Htok⟩, %id, %cid, Hf⟩
  obtain ⟨-, hia, hca, hsio⟩ := hp
  ihave Harea : walAreaHeld a 1 $$ [Hpath Hres Hcp]
  · iunfold walAreaHeld
    iframe Hpath Hres Hcp Hao
    ipureintro; exact ⟨hia, hca, hP⟩
  wp_apply (wal.Unsaved.wp_blankRH hUn lg a id cid walFresh 1 hia hca) $$ [Hf Harea] as %b %err ⟨Harea, Hr⟩
  · iframe Hf Harea; try iframe #
  iapply HΦ
  icases Hr with (⟨%hb, Hf⟩ | ⟨%hb, Hf⟩)
  · ileft
    isplitr
    · ipureintro; exact hb
    iunfold walAreaHeld at Harea
    icases Harea with ⟨-, Hpath, Hres, Hcp, -⟩
    iunfold walAreaTornA
    isplitr
    · ipureintro; exact ⟨rfl, hia, hca, hsio⟩
    iframe Hao Hdd Hpath Hres Hcp Htok
    iexists id, cid
    iexact Hf
  · iright
    isplitr
    · ipureintro; exact hb
    iframe Harea Hdd Htok
    iexists id, cid
    iexact Hf

/-- (D1e) **The file system does not fail on a WAL area's directory nor below it**, at the area's semantics, when
its no-error set covers the directory (`walAreaTornA`'s `a.Sio.path a.dir`): the set covers every inode
(`a.cov`) and every path below the directory (`a.covP`: a path `dir/t` is `Fs.child dir t`). -/
theorem walA_noErrOn_dir (a : WalA GF) (h : a.Sio.path a.dir) :
    (letI := a.ext; Fs.FsNoErrOn (fun p => p = a.dir ∨ IsUnder a.dir p)) := by
  letI := a.ext
  haveI := a.sat
  haveI := a.satL
  refine Fs.fsNoErrOn_of a.Sio a.cov ?_
  intro p hp
  rcases hp with rfl | rfl | ⟨t, rfl⟩
  · exact h
  · exact h
  · have := a.covP t
    simpa [Fs.child, List.append_assoc] using this

/-- (D1e) **`Unsaved(lg, a.dir)` on case (D)'s area, no file-system error** (`wal.Unsaved.wp_tornA` with its third
arm refuted by `walA_noErrOn_dir`: the area's own no-error set covers the WAL directory and below, no premise):
`(true, nil)` with the area back; or another answer, with the area's whole share, the root's durability and the crash
token, and the files with the pin's witness, `walFilesRH` (a hard stop) or `walFilesTorn` (a `Type`-0 record). -/
theorem wal.Unsaved.wp_tornA2
    (hUn : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.Unsaved.spec (GF := GF) walSrvMr)
    [go.BasicIntoValInj] (lg : Loc) (a : WalA GF) (hP : Fs.PathFits a.dir) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk lg ∗
        walAreaTornA a a.dir }}
      (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Unsaved)) (Val #lg)) (Val #a.dir))
    {{ (b : Bool) (err : GoInterface), RET (PairV #b #err);
        (⌜b = true ∧ err = GoInterface.nil⌝ ∗ walAreaTornA a a.dir) ∨
        (⌜b = false ∨ err ≠ GoInterface.nil⌝ ∗ walAreaHeld a 1 ∗
          (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
           iprop(WalFs.dirDurable a.r ∗ WalFs.walCrashTok)) ∗
          ∃ (id cid : w64), walFilesRH a id cid walFresh [] ∨ walFilesTorn a id cid walFresh []) }} := by
  iintro %Φ ⟨#Hpkg, #Hzap, Ht⟩ HΦ
  iunfold walAreaTornA at Ht
  icases Ht with ⟨%hp, Hr, Hf⟩
  have hne := walA_noErrOn_dir a hp.2.2.2
  wp_apply (wal.Unsaved.wp_tornA hUn lg a hP) $$ [Hr Hf] as %b %err Hres
  · iframe #
    iunfold walAreaTornA
    iframe Hr Hf
    ipureintro; exact hp
  iapply HΦ
  icases Hres with (H1 | ⟨%hb, Harea, Hdd, %id, %cid, Hw⟩)
  · ileft; iexact H1
  iright
  isplitr
  · ipureintro; exact hb
  iframe Harea Hdd
  iexists id, cid
  icases Hw with (Hw | Hw | ⟨%hfs, -⟩)
  · ileft; iexact Hw
  · iright; iexact Hw
  · exact (hfs hne).elim

end unsaved

end EtcdGrove
end Perennial
