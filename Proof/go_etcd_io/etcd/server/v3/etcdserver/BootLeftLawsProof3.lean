/- Lean-first (no Rocq counterpart).

**The blank-WAL branch's laws proved at the states of `BootLeftStates.lean`** (#85 route A, 2026-12-10;
`bootstrap.go:78-100` at the etcd fork pin), given the program's file-extension instances (`bootFs.fsCtx.law`: the
file system fails on no path):

* `wal.Unsaved` (`bootLeft.unsaved_holds`): on a clean blank WAL (`walBlankV`: `Create`'s, the empty history, nothing
  cut or purged, its incarnation clean) `wal.Unsaved.spec`'s clean arm answers `(true, nil)` unless the file system
  fails on the WAL directory, which it does not: so its `(false, nil)` and error arms are unreachable (`Fh = Fe =
  False`), and the `haveWAL` path's laws hold vacuously (`bootLeft.haveBackend_false`, `haveDirW_false`,
  `haveTorn_false`). Go: `unsaved.go:36-94` reads `Create`'s three records, then the preallocated zeros as `io.EOF`.
* `removeBackendDurably` (`bootLeft.rmBackend_holds`): the backend's name `member/snap/db` unlinked (lent to the call
  by the caller itself, `bootLeft.osAUnc_own`) or already free; no error (`FsNoErrOn` of its paths), the name free.
* `wal.Discard` (`bootLeft.discard_holds`): the WAL renamed aside (`AU₁`, the view at `i + 1` unnamed) and its parent
  synced (`AU₂`: no WAL at `i + 2`), both updates served from the owned view; then the WAL part `bootLeft.walPartU`
  (no WAL) and the open's input at the free name (`sFx (some ∅)`), or an error.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeftLawsProof2
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.Unsaved
public import Spec.go_etcd_io.etcd.server.v3.storage.wal.Discard
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.removeBackendDurably

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section paths
variable [GooseExts]

/-- **`wal.Discard`'s temporary directory fits** (`dir.tmp`): the WAL directory `r/wal` of an area whose directory
fits gives `r/wal.tmp` (its last component 7 bytes). -/
theorem bootLeft.pathFits_walTmp {r dir : GoString} (hin : WalFs.InArea r dir go!"wal") (hf : Fs.DirFits dir) :
    Fs.PathFits (dir ++ go!".tmp") := by
  have e1 : dir = Fs.child r go!"wal" := by rw [hin.2]; simp [Fs.child]; rfl
  have e2 : dir ++ go!".tmp" = Fs.child r (go!"wal" ++ go!".tmp") := by rw [e1]; simp [Fs.child]
  have hw : Fs.WinOk r := fun q hq hl =>
    hf.2 q (hq.trans (by rw [e1]; exact (List.prefix_append _ _).isInfix)) hl
  have hb : (go!"wal" ++ go!".tmp").length = 7 := by rfl
  have hl := hf.1
  rw [e1] at hl
  simp only [Fs.child, List.length_append, List.length_cons] at hl
  have hw3 : (go!"wal").length = 3 := by rfl
  rw [e2]
  exact Fs.pathFits_child hw (by omega) (by omega)

end paths

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- Given the program's instances, the file system fails on no path, at the area's instances. -/
theorem bootLeft.noErrOn (hC : bootFs.fsCtx.law (GF := GF)) (a : WalA GF) (Ps : GoString → Prop) :
    (letI := a.ext; Fs.FsNoErrOn Ps) := by
  obtain ⟨ne, -⟩ := bootFs.theFs_area hC a.ext a.semOk a.has
  obtain ⟨Sio, hi, hp, h1, h2⟩ := ne.ok
  exact ⟨Sio, hi, h1, h2, fun p _ => hp p⟩

/-- **An owned resource serves an `osAUnc` at once** (a self-lend: the outcome is the update's result). -/
theorem bootLeft.osAUnc_own [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] {A : Type} (α : IProp GF) (β : A → IProp GF) :
    α ⊢ Fs.osAUnc α β β := by
  iintro Ha
  iapply Fs.osAU_osAUnc
  unfold Fs.osAU
  iauintro
  unfold atomic_acc
  isimp only [texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ Fs.osAuMask from Std.LawfulSet.empty_subset)
  iintro Hclose
  iframe Ha
  isplit
  · iintro Ha
    imod Hclose with -
    imodintro
    iexact Ha
  · iintro %o Hb
    imod Hclose with -
    imodintro
    iexact Hb

/-- **`bootLeft.unsaved.law` at the states**: `(true, nil)`, the state unchanged (see the file header). -/
theorem bootLeft.unsaved_holds
    (hUn : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Unsaved.spec (GF := GF) walSrvMr)
    (hC : bootFs.fsCtx.law (GF := GF))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (p : bootLeft.Ix GF) :
    bootLeft.unsaved.law cfg (bootLeft.sFt cfg p) (bootLeft.sFt cfg p) iprop(False) iprop(False) := by
  obtain ⟨a, c⟩ := p
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro %Φ ⟨#Hpkg, #Hzap, Ht⟩ HΦ
  iunfold bootLeft.sFt at Ht
  icases Ht with ⟨Hr, Hb, Hx⟩
  iunfold bootLeft.walRest at Hr
  icases Hr with ⟨%hw, %hgeo, Hk, Hct⟩
  iunfold bootLeft.walBlankV at Hb
  icases Hb with ⟨%i, %d, Hdi, %hdf, #Hcl⟩
  iunfold walAreaFreshAK at Hk
  icases Hk with ⟨%hp, #Hok, #Hdur, Hp, Hres, Hperm, Hu⟩
  obtain ⟨hdir, hin, hcl, hpath⟩ := hp
  have hnm : NameOk go!"wal" := by unfold NameOk; decide
  have hfits : Fs.DirFits a.dir := a.fits
  rw [hw, ← hdir]
  ihave Hau := au_own (WalFs.walDirIsI a.dir i) (some d) (fun x => x) WalFs.walAuMask $$ Hdi
  ihave Hau := wal.Exist.au_nc a.dir i _ $$ Hau
  wp_apply (hUn cfg.Logger' a.R a.jr a.r a.dir go!"wal" 1
      (fun o' => iprop(⌜o' = some d⌝ ∗ WalFs.walDirIsI a.dir i (some d))) i true hin hnm hcl hfits)
    $$ [Hp Hres Hperm Hu Hau] as %b %err ⟨Hp, Hres, Hperm, Hu, %o, ⟨%ho, Hdi⟩, -, %hcl', -⟩
  · simp only [↓reduceIte]
    iframe Hp Hres Hperm Hu Hau Hcl
    iframe #
  subst ho
  have hne := bootLeft.noErrOn hC a (fun p => p = a.dir ∨ IsUnder a.dir p)
  obtain ⟨rfl, rfl⟩ := (hcl' rfl ⟨d, rfl, hdf⟩).resolve_right (fun h => h hne)
  iapply HΦ
  ileft
  isplitr
  · ipureintro; first | exact ⟨rfl, rfl⟩ | rfl | trivial
  iunfold bootLeft.sFt
  iframe Hx
  isplitl [Hp Hres Hperm Hu Hct]
  · iunfold bootLeft.walRest
    iframe Hct
    isplitr
    · ipureintro; exact hw
    isplitr
    · ipureintro; exact hgeo
    iunfold walAreaFreshAK
    iframe Hok Hdur Hp Hres Hperm Hu
    ipureintro; exact ⟨hdir, hin, hcl, hpath⟩
  iunfold bootLeft.walBlankV
  iexists i, d
  iframe Hdi Hcl
  ipureintro; exact hdf

/-- The `haveWAL` path's backend from `Unsaved`'s unreachable arms. -/
theorem bootLeft.haveBackend_false (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    bootLeft.haveBackend.law (GF := GF) cfg iprop((False : IProp GF) ∨ False) (fun _ => iprop(False)) := by
  iintro %Φ ⟨-, -, H⟩ HΦ
  iexfalso
  icases H with (H | H) <;> iexact H

/-- The `haveWAL` path's probe, unreachable. -/
theorem bootLeft.haveDirW_false (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    bootLeft.haveDirW.law (GF := GF) cfg (fun _ => iprop(False)) (fun _ => iprop(False)) := by
  intro bkl
  iintro %Φ ⟨-, H⟩ HΦ
  iexfalso; iexact H

/-- The `haveWAL` path's end, unreachable. -/
theorem bootLeft.haveTorn_false (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    bootLeft.haveTorn.law (GF := GF) cfg (fun _ => iprop(False)) := by
  intro bkl
  iintro %Φ ⟨-, -, H⟩ HΦ
  iexfalso; iexact H

/-- **`bootLeft.rmBackend.law` at the states** (see the file header). -/
theorem bootLeft.rmBackend_holds (hRm : removeBackendDurably.spec (GF := GF) (hG := hG))
    (hC : bootFs.fsCtx.law (GF := GF))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hd : Fs.DirFits cfg.DataDir') (p : bootLeft.Ix GF) :
    bootLeft.rmBackend.law cfg (bootLeft.sFt cfg p) (bootLeft.sFv cfg p) := by
  obtain ⟨a, c⟩ := p
  letI := a.ext; letI := a.semOk; letI := a.has
  have hok := bootSnap.snapNames_ok hd go!"db" (by simp [snap.snapDirNames])
  have hmem : (Fs.NameSet.only [go!"db"]).Mem go!"db" := by simp [Fs.NameSet.Mem]
  have hne := bootLeft.noErrOn hC a (backendPathsOf cfg.DataDir')
  iintro %Φ ⟨#Hpkg, #Hzap, Ht⟩ HΦ
  iunfold bootLeft.sFt at Ht
  icases Ht with ⟨Hr, Hb, Hx⟩
  iunfold bootLeft.sFx0 at Hx
  unfold bootLeft.dbSideF
  icases Hx with ⟨%R, %dq, %j, %qc, %h, #Hinv, #Hsh, Hp, Hcp, Hn, Hdb⟩
  icases (Fs.osNames_join j (.only [go!"db"]) _ _ h (Qp.half_add_half 1)).2 $$ Hn with ⟨Hq, Hr2⟩
  icases Hdb with (%hn | ⟨%i, %hi, -⟩)
  · wp_apply (hRm cfg R j (.only [go!"db"]) dq qc (1 : Qp).half (1 : Qp).half h (fun _ => iprop(True)) hmem
        (Qp.half_add_half 1) hd) $$ [Hp Hcp Hq] as %err ⟨-, Hp, Hcp, %herr, Hout⟩
    · iframe Hp Hcp Hq; iframe #
      ileft; ipureintro; exact hn
    have he : err = interface.nil := herr.resolve_right (fun h => h hne)
    subst he
    icases Hout with (⟨-, Hq⟩ | ⟨%i', %o, %hi', -⟩)
    · ihave Hn := (Fs.osNames_join j (.only [go!"db"]) _ _ h (Qp.half_add_half 1)).1 $$ [Hq Hr2]
      · iframe
      iapply HΦ
      iright
      isplitr
      · ipureintro; rfl
      iunfold bootLeft.sFv
      iframe Hr Hb
      unfold backend.fileFreeF
      iexists R, config.snapDirOf cfg.DataDir', go!"db", dq, j, qc, h
      iframe Hinv Hsh Hp Hcp Hn
      ipureintro; exact ⟨bootSnap.backendPathOf_child _, hok.1, hn, hok.2⟩
    · rw [hn] at hi'; cases hi'
  · ihave Hau := bootLeft.osAUnc_own (Fs.osNames j (.only [go!"db"]) (DFrac.own (1 : Qp).half) h)
      (rmFileOutN j (.only [go!"db"]) go!"db" i h (DFrac.own (1 : Qp).half)) $$ Hr2
    wp_apply (hRm cfg R j (.only [go!"db"]) dq qc (1 : Qp).half (1 : Qp).half h
        (rmFileOutN j (.only [go!"db"]) go!"db" i h (DFrac.own (1 : Qp).half)) hmem
        (Qp.half_add_half 1) hd) $$ [Hp Hcp Hq Hau] as %err ⟨-, Hp, Hcp, %herr, Hout⟩
    · iframe Hp Hcp Hq; iframe #
      iright; iexists i; iframe Hau; ipureintro; exact hi
    have he : err = interface.nil := herr.resolve_right (fun h => h hne)
    subst he
    icases Hout with (⟨%hn, -⟩ | ⟨%i', %o, %hi', HQ, Hq, Hw⟩)
    · rw [hi] at hn; cases hn
    rw [hi] at hi'
    cases hi'
    ihave Hw := Hw $$ []
    · ipureintro; exact hne
    icases Hw with ⟨%n, -, %ho⟩
    obtain ⟨x, s, rfl, -⟩ := ho
    simp only [rmFileOutN, Fs.claimOut]
    icases HQ with ⟨-, HQ⟩
    icases Hq with ⟨-, Hq⟩
    ihave Hn := (Fs.osNames_join j (.only [go!"db"]) _ _ _ (Qp.half_add_half 1)).1 $$ [Hq HQ]
    · iframe
    iapply HΦ
    iright
    isplitr
    · ipureintro; rfl
    iunfold bootLeft.sFv
    iframe Hr Hb
    unfold backend.fileFreeF
    iexists R, config.snapDirOf cfg.DataDir', go!"db", dq, j, qc,
      (h.log x (rmFileEnt j go!"db" i s) (Fs.restrictN (.only [go!"db"]) (GMap.delete go!"db" h.cur)))
    iframe Hinv Hsh Hp Hcp Hn
    ipureintro
    refine ⟨bootSnap.backendPathOf_child _, hok.1, ?_, hok.2⟩
    simp only [Fs.NamesH.log]
    rw [Fs.restrictN_lookup _ _ _ hmem, GMap.lookup_delete_eq]

/-- **`bootLeft.discard.law` at the states** (see the file header). -/
theorem bootLeft.discard_holds
    (hDis : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF],
      wal.Discard.spec (GF := GF) walSrvMr)
    (hC : bootFs.fsCtx.law (GF := GF))
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (p : bootLeft.Ix GF) :
    bootLeft.discard.law cfg (bootLeft.sFv cfg p) (bootLeft.sFx cfg) := by
  obtain ⟨a, c⟩ := p
  obtain ⟨ne, hfs⟩ := bootFs.theFs_area hC a.ext a.semOk a.has
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro %Φ ⟨#Hpkg, #Hzap, Hv⟩ HΦ
  iunfold bootLeft.sFv at Hv
  icases Hv with ⟨Hr, Hb, Hf⟩
  iunfold bootLeft.walRest at Hr
  icases Hr with ⟨%hw, %hgeo, Hk, Hct⟩
  iunfold bootLeft.walBlankV at Hb
  icases Hb with ⟨%i, %d, Hdi, -, -⟩
  iunfold walAreaFreshAK at Hk
  icases Hk with ⟨%hp, #Hok, #Hdur, Hp, Hres, Hperm, Hu⟩
  obtain ⟨hdir, hin, hcl, hpath⟩ := hp
  have hnm : NameOk go!"wal" := by unfold NameOk; decide
  have hf := a.fits
  rw [hw, ← hdir]
  -- `AU₁`: the rename, from the owned view
  ihave Hau1 : Fs.osAUncX (L := hG.goose_localGS) (fun d : WalDur => WalFs.walDiskAtI a.dir i d)
      (fun d (_ : Unit) => iprop(WalFs.walDiskAtI a.dir (i + 1) { d with named := false } ∗
        □ (WalFs.walCleanI a.dir i -∗ WalFs.walCleanI a.dir (i + 1))))
      (fun d _ => WalFs.walDiskAtI a.dir (i + 1) { d with named := false }) WalFs.walAuMask $$ [Hdi]
  · iapply Fs.au_osAUncX
    iauintro
    unfold atomic_acc
    isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ WalFs.walAuMask from Std.LawfulSet.empty_subset)
    iintro Hclose
    iexists d
    iunfold WalFs.walDiskAtI
    iframe Hdi
    isplit
    · iintro Hd
      imod Hclose with -
      imodintro
      iexact Hd
    · iintro ⟨Hd, -⟩
      imod Hclose with -
      imodintro
      iexact Hd
  -- `AU₂`: the parent's fsync, no WAL at `i + 2`
  ihave Hau2 : iprop(∀ d : WalDur, WalFs.walDiskAtI a.dir (i + 1) { d with named := false } -∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
        AU <{ ∃∃ d' : WalDur, WalFs.walDiskAtI a.dir (i + 1) d' }> @ WalFs.walAuMask, ∅
          <{ WalFs.walAbsentI a.dir (i + 2), COMM notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
            WalFs.walAbsentI a.dir (i + 2) }>) $$ []
  · iintro %d' Hd Hnc
    iauintro
    unfold atomic_acc
    isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
    iapply fupd_mask_intro (show (∅ : CoPset) ⊆ WalFs.walAuMask from Std.LawfulSet.empty_subset)
    iintro Hclose
    iexists { d' with named := false }
    iframe Hd
    isplit
    · iintro Hd
      imod Hclose with -
      imodintro
      iframe
    · iintro Hab
      imod Hclose with -
      imodintro
      iframe Hnc Hab
  wp_apply (hDis cfg.Logger' a.R a.jr a.r a.dir go!"wal" (1 : Qp) i
      (fun d => WalFs.walDiskAtI a.dir (i + 1) { d with named := false }) (WalFs.walAbsentI a.dir (i + 2))
      hin hnm (by have := hf.1; omega) hcl
      ⟨bootLeft.noErrOn hC a _, bootLeft.pathFits_walTmp hin hf, ⟨by have := hf.1; omega, hf.2⟩⟩)
    $$ [Hp Hres Hperm Hu Hau1 Hau2] as %err ⟨Hp, Hperm, Hq⟩
  · iframe Hp Hres Hperm Hu Hau1 Hau2
    iframe #
  iapply HΦ
  icases Hq with (⟨%he, #Hfe, -⟩ | ⟨%he, Hres, Hu, Hab⟩ | ⟨%he, #Hfe, -⟩)
  · ileft; iframe Hfe; ipureintro; exact he
  · iright
    isplitr
    · ipureintro; exact he
    isplitl [Hp Hres Hperm Hu Hct Hab]
    · iunfold bootLeft.walPartU
      isplitr
      · ipureintro; exact hw
      iexists a
      iframe Hct
      isplitl [Hp Hres Hperm Hu]
      · iunfold walAreaFreshAK
        iframe Hok Hdur Hp Hres Hperm Hu
        ipureintro; exact ⟨hdir, hin, hcl, hpath⟩
      isplitl
      · iexists i + 2, none
        iunfold WalFs.walAbsentI at Hab
        iframe Hab
        ipureintro; exact Or.inl rfl
      · ipureintro; exact hgeo
    iexists (some ∅)
    unfold bootLeft.sFx
    isplitl
    · simp only [backend.fileHolds, backend.onFs_some hfs]
      unfold backend.fileFreeF backend.fileHoldsF
      icases Hf with ⟨%R, %dd, %b, %dq, %j, %qc, %h, %hpf, #Hinv, #Hsh, Hp, Hcp, Hnm⟩
      obtain ⟨hp1, hb, hi, hfp⟩ := hpf
      iexists R, dd, b, dq, j, qc, h
      iframe Hinv Hsh Hp Hcp Hnm
      isplitr
      · ipureintro; exact ⟨hp1, hb, hfp⟩
      unfold bbolt.nameHolds
      iright; ipureintro; exact ⟨hi, rfl⟩
    · ipureintro; exact Or.inl rfl
  · ileft; iframe Hfe; ipureintro; exact he

end laws

end EtcdGrove
end Perennial
