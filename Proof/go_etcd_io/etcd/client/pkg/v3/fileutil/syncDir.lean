/-
The proof of `Spec/go_etcd_io/etcd/client/pkg/v3/fileutil/syncDir.lean`, over `OpenDir`'s and
`Fsync`'s directory specs.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.syncDir
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.FsyncS
public import Proof.os.NsAbove
public import Proof.os.CloseNE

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

theorem go_etcd_io.etcd.client.pkg.v3.fileutil.syncDir.wp_proof
    (wp_OpenDir : go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir.spec (GF := GF) (hG := hG))
    (wp_Fsync : go_etcd_io.etcd.client.pkg.v3.fileutil.Fsync.specDirS (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.client.pkg.v3.fileutil.syncDir.spec (GF := GF) (hG := hG) := by
  intro p R j dq qc n
  wp_start as ⟨#Hinv, #Hsi, Hp, Hperm, #Hlb⟩
  wp_auto
  wp_apply wp_OpenDir p R j dq qc $$ [Hp Hperm] as %f %err ⟨Hp, Hperm, Hr⟩
  · iframe; (repeat' isplitl []) <;> (first | iassumption | iPkgInit)
  icases Hr with (⟨%fd, %herr, Hf, Hfd⟩ | ⟨%herr, #Hfe, -, %hw⟩)
  · subst herr
    wp_auto
    wp_apply wp_Fsync f fd p (DFrac.own 1) R j .idle n $$ [Hf Hfd] as %e ⟨Hf, Hfd, He⟩
    · iframe; isplitl [] <;> try iassumption
      isplitl [] <;> iassumption
    icases He with (⟨%he, #Hfe, #Hek⟩ | ⟨%he, #Hc⟩)
    · cases e with
      | nil => exact absurd rfl he.1
      | ok i =>
        wp_auto
        wp_apply os.File.Close.wp_dirS f fd p j .idle $$ [Hf Hfd] as %e' -
        · iframe; iassumption
        iapply HΦ
        isplitr
        · iapply fmtErrorOkOrNil_of $$ Hfe
        iframe
        ileft; ipureintro; exact ⟨he.1, Or.inl fun h => he.2 h.on⟩
    · subst he
      wp_auto
      by_cases hF : FsNoErr
      · -- no error: the close returns `nil` (`Close.wp_dirSNE`)
        obtain ⟨Sio, hino, h1, h2, -⟩ := hF
        wp_apply os.File.Close.wp_dirSNE hino f fd p j .idle $$ [Hf Hfd]
        · iframe; iassumption
        iintro -
        try wp_auto
        iapply HΦ
        isplitr
        · iapply fmtErrorOkOrNil_nil
        iframe
        iright; isplitr
        · ipureintro; rfl
        iassumption
      · wp_apply os.File.Close.wp_dirS f fd p j .idle $$ [Hf Hfd] as %e' ⟨#Hfe', -⟩
        · iframe; iassumption
        iapply HΦ
        isplitr
        · iexact Hfe'
        iframe
        by_cases he' : e' = interface.nil
        · iright; isplitr
          · ipureintro; exact he'
          iassumption
        · ileft; ipureintro; exact ⟨he', Or.inl hF⟩
  · obtain ⟨herr, rfl⟩ := herr
    cases err with
    | nil => exact absurd rfl herr
    | ok i =>
      wp_auto
      iapply HΦ
      isplitr
      · iexact Hfe
      iframe
      ileft; ipureintro; exact ⟨herr, hw⟩

/-- `syncDir` of a strict ancestor of a root: `OpenDir`'s outside fd (`OpenDir.specAboveRoot`), its
`Sync` (`fileutil.Fsync` is `f.Sync()`) and `Close` (`os.File.Sync.wp_outS`, `Close.wp_outS`). -/
theorem go_etcd_io.etcd.client.pkg.v3.fileutil.syncDir.wp_proofAboveRoot
    (wp_OpenDir : go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir.specAboveRoot (GF := GF) (hG := hG))
    (wp_Fsync : go_etcd_io.etcd.client.pkg.v3.fileutil.Fsync.specOutS (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.client.pkg.v3.fileutil.syncDir.specAboveRoot (GF := GF) (hG := hG) := by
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
      wp_apply os.File.Close.wp_outS f fd p $$ [Hf Hfd] as %e' -
      · iframe; iassumption
      iapply HΦ
      iexact Hfe
    | nil =>
      wp_auto
      wp_apply os.File.Close.wp_outS f fd p $$ [Hf Hfd] as %e' #Hfe'
      · iframe; iassumption
      iapply HΦ
      iexact Hfe'
  · obtain ⟨herr, rfl⟩ := herr
    cases err with
    | nil => exact absurd rfl herr
    | ok i =>
      wp_auto
      iapply HΦ
      iapply fmtErrorOkOrNil_of $$ Hfe

end proof

end EtcdGrove
end Perennial
