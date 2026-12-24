/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/backend/syncParentDir.lean` (defrag landing 2a, 2026-12-18):
`filepath.Dir(child d b)` is `d` (`d` a clean absolute path, as every path in the shared mode is), then
`fileutil.syncDir`'s proof (`Proof/go_etcd_io/etcd/client/pkg/v3/fileutil/syncDir.lean`), the code being the
same: `fileutil.OpenDir`'s and `fileutil.Fsync`'s directory specs and the close of a directory fd
(`os.File.Close.wp_proofDirS`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.backend.syncParentDir
public import Spec.path.filepath.Dir
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.FsyncS
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.PkgInit
public import Proof.path.filepath.PkgInit
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.PipeLemmas
public import Proof.path.filepath.Names
public import Proof.errors.ErrReadable

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs

/-- `filepath.Dir(d/b)` of a clean absolute `d` and a name `b`: `d`. -/
private theorem spd_dir_child {d b : GoString} (hd : filepath.CleanAbs d) (hb : NameOk b) :
    path.dirModel (child d b) = d := by
  have h := filepath.dirModel_name d b hd (WalFs.cleanSeg_of_nameOk hb)
  have e : d ++ [path.slash] ++ b = child d b := by simp [child]; rfl
  rw [e] at h
  exact h

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- A path in the shared mode is a clean absolute path; the spine kept. -/
private theorem spd_osPathS_cleanAbs [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
    (R : Roots) (d : GoString) (dq : DFrac) (j : Ino) :
    osPathS (GF := GF) R d dq j ⊢ osPathS R d dq j ∗ ⌜filepath.CleanAbs d⌝ := by
  unfold osPathS
  iintro ⟨%r, %j0, %cs, %h, Hs⟩
  obtain ⟨hR, hr, hcs, rfl⟩ := h
  isplitl [Hs]
  · iexists r, j0, cs; iframe; ipureintro; exact ⟨hR, hr, hcs, rfl⟩
  · ipureintro; exact WalFs.cleanAbs_joinPath hR hr hcs

theorem backend.syncParentDir.wp_proof
    (wp_Dir : filepath.Dir.spec (GF := GF) (hG := hG))
    (wp_OpenDir : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir.spec (GF := GF) (hG := hG))
    (wp_Fsync : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      go_etcd_io.etcd.client.pkg.v3.fileutil.Fsync.specDirS (GF := GF) (hG := hG)) :
    backend.syncParentDir.spec (GF := GF) (hG := hG) := by
  intro _ _ _ d b R j dq qc n hb
  wp_start as ⟨#Hinv, #Hsi, Hp, Hperm, #Hlb⟩
  ihave ⟨Hp, %hd⟩ := spd_osPathS_cleanAbs R d dq j $$ Hp
  ihave #Hfupkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil $$ []
  · iPkgInit
  ihave #Hsys0 : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsys0
  ihave #Hfppkg : isPkgInit (PROP := IProp GF) pkg_id.path.filepath $$ []
  · iPkgInit
  try wp_auto
  wp_apply wp_Dir (child d b) as %pd %hpd
  rw [spd_dir_child hd hb] at hpd
  subst pd
  try wp_auto
  wp_apply wp_OpenDir d R j dq qc $$ [Hp Hperm] as %f %err ⟨Hp, Hperm, Hr⟩
  · iframe; iframe #
  icases Hr with (⟨%fd, %herr, Hf, Hfd⟩ | ⟨%herr, -, #Hek⟩)
  · subst herr
    try wp_auto
    wp_apply wp_Fsync f fd d (DFrac.own 1) R j .idle n $$ [Hf Hfd] as %e ⟨Hf, Hfd, He⟩
    · iframe; iframe #
    icases He with (⟨%he, -, #Hek⟩ | ⟨%he, #Hc⟩)
    · cases e with
      | nil => exact absurd rfl he.1
      | ok i =>
        try wp_auto
        wp_apply os.File.Close.wp_proofDirS f fd d j .idle $$ [Hf Hfd] as %e' -
        · iframe; iframe #
        iapply HΦ
        isplitr
        · iapply errReadableOrNil_osErrKnown; iframe #
        iframe
        ileft; ipureintro; exact he.1
    · subst he
      try wp_auto
      wp_apply os.File.Close.wp_proofDirS f fd d j .idle $$ [Hf Hfd] as %e' ⟨-, #Hek'⟩
      · iframe; iframe #
      iapply HΦ
      isplitr
      · iapply errReadableOrNil_osErrKnown; iframe #
      iframe
      by_cases he' : e' = interface.nil
      · iright; isplitr
        · ipureintro; exact he'
        iassumption
      · ileft; ipureintro; exact he'
  · obtain ⟨herr, rfl⟩ := herr
    cases err with
    | nil => exact absurd rfl herr
    | ok i =>
      try wp_auto
      iapply HΦ
      isplitr
      · iapply errReadableOrNil_osErrKnown; iframe #
      iframe
      ileft; ipureintro; exact herr

end proof

end EtcdGrove
end Perennial
