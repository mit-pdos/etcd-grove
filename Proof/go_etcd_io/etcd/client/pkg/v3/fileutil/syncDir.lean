/-
The proof of `Spec/go_etcd_io/etcd/client/pkg/v3/fileutil/syncDir.lean`, over `OpenDir`'s and
`Fsync`'s directory specs.
-/
module

public import Proof.errors.OsErr
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.syncDir
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.FsyncS
public import Proof.os.NsAbove

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]
variable [os_sem : os.Assumptions] [go.BasicIntoValInj]

/-- `wp_proof` for any predicate of the error that the OS's errors meet (`OsErr`). -/
theorem go_etcd_io.etcd.client.pkg.v3.fileutil.syncDir.wp_proofErr (E : GoInterface → IProp GF) [OsErr E]
    (wp_OpenDir : go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir.spec (GF := GF) (hG := hG))
    (wp_Fsync : go_etcd_io.etcd.client.pkg.v3.fileutil.Fsync.specDirS (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.client.pkg.v3.fileutil.syncDir.specErr E (GF := GF) (hG := hG) := by
  intro p R j dq qc n
  wp_start as ⟨#Hinv, #Hsi, Hp, Hperm, #Hlb⟩
  ihave #Hsys0 : isPkgInit (PROP := IProp GF) pkg_id.syscall $$ []
  · iPkgInit
  ihave #Hsys := syscall.errnoOk_of_isPkgInit $$ Hsys0
  wp_auto
  wp_apply wp_OpenDir p R j dq qc $$ [Hp Hperm] as %f %err ⟨Hp, Hperm, Hr⟩
  · iframe; (repeat' isplitl []) <;> (first | iassumption | iPkgInit)
  icases Hr with (⟨%fd, %herr, Hf, Hfd⟩ | ⟨%herr, -, #Hek⟩)

  · subst herr
    wp_auto
    wp_apply wp_Fsync f fd p (DFrac.own 1) R j .idle n $$ [Hf Hfd] as %e ⟨Hf, Hfd, He⟩
    · iframe; isplitl [] <;> try iassumption
      isplitl [] <;> iassumption
    icases He with (⟨%he, -, #Hek⟩ | ⟨%he, #Hc⟩)
    · cases e with
      | nil => exact absurd rfl he.1
      | ok i =>
        wp_auto
        wp_apply os.File.Close.wp_proofDirS f fd p j .idle $$ [Hf Hfd] as %e' -
        · iframe; iassumption
        iapply HΦ
        isplitr
        · iapply (osErrKnown_osErrOrNil E _) $$ Hsys Hek
        iframe
        ileft; ipureintro; exact he.1
    · subst he
      wp_auto
      wp_apply os.File.Close.wp_proofDirS f fd p j .idle $$ [Hf Hfd] as %e' ⟨-, #Hek'⟩
      · iframe; iassumption
      iapply HΦ
      isplitr
      · iapply (osErrKnown_osErrOrNil E _) $$ Hsys Hek'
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
      wp_auto
      iapply HΦ
      isplitr
      · iapply (osErrKnown_osErrOrNil E _) $$ Hsys Hek
      iframe
      ileft; ipureintro; exact herr

theorem go_etcd_io.etcd.client.pkg.v3.fileutil.syncDir.wp_proof
    (wp_OpenDir : go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir.spec (GF := GF) (hG := hG))
    (wp_Fsync : go_etcd_io.etcd.client.pkg.v3.fileutil.Fsync.specDirS (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.client.pkg.v3.fileutil.syncDir.spec (GF := GF) (hG := hG) :=
  go_etcd_io.etcd.client.pkg.v3.fileutil.syncDir.wp_proofErr (fmtErrorOk (GF := GF) (hG := hG)) wp_OpenDir wp_Fsync

/-- `wp_proofAboveRoot` for any predicate of the error that the OS's errors meet (`OsErr`). -/
theorem go_etcd_io.etcd.client.pkg.v3.fileutil.syncDir.wp_proofAboveRootErr (E : GoInterface → IProp GF) [OsErr E]
    (wp_OpenDir : go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir.specAboveRootErr E (GF := GF) (hG := hG))
    (wp_Fsync : go_etcd_io.etcd.client.pkg.v3.fileutil.Fsync.specOutSErr E (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.client.pkg.v3.fileutil.syncDir.specAboveRootErr E (GF := GF) (hG := hG) := by
  intro p R hp
  wp_start as ⟨#Hinv, #Hsi, #Hab⟩
  wp_auto
  wp_apply wp_OpenDir p R hp $$ [] as %f %err Hr
  · (repeat' isplitl []) <;> (first | iassumption | iPkgInit)
  icases Hr with (⟨%fd, %herr, Hf, Hfd⟩ | ⟨%herr, #Hfe⟩)
  · subst herr
    wp_auto
    wp_apply wp_Fsync f fd p (DFrac.own 1) $$ [Hf Hfd] as %e ⟨#Hfe, Hf, Hfd⟩
    · iframe; iassumption
    cases e with
    | ok i =>
      wp_auto
      wp_apply os.File.Close.wp_proofOutSErr E f fd p $$ [Hf Hfd] as %e' -
      · iframe; iassumption
      iapply HΦ
      iexact Hfe
    | nil =>
      wp_auto
      wp_apply os.File.Close.wp_proofOutSErr E f fd p $$ [Hf Hfd] as %e' #Hfe'
      · iframe; iassumption
      iapply HΦ
      iexact Hfe'
  · obtain ⟨herr, rfl⟩ := herr
    cases err with
    | nil => exact absurd rfl herr
    | ok i =>
      wp_auto
      iapply HΦ
      iapply errOrNil_of E $$ Hfe

/-- `syncDir` of a strict ancestor of a root: `OpenDir`'s outside fd (`OpenDir.specAboveRoot`), its
`Sync` (`fileutil.Fsync` is `f.Sync()`) and `Close` (`os.File.Sync.wp_proofOutS`, `Close.wp_proofOutS`). -/
theorem go_etcd_io.etcd.client.pkg.v3.fileutil.syncDir.wp_proofAboveRoot
    (wp_OpenDir : go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir.specAboveRoot (GF := GF) (hG := hG))
    (wp_Fsync : go_etcd_io.etcd.client.pkg.v3.fileutil.Fsync.specOutS (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.client.pkg.v3.fileutil.syncDir.specAboveRoot (GF := GF) (hG := hG) :=
  go_etcd_io.etcd.client.pkg.v3.fileutil.syncDir.wp_proofAboveRootErr (fmtErrorOk (GF := GF) (hG := hG)) wp_OpenDir wp_Fsync

end proof

end EtcdGrove
end Perennial
