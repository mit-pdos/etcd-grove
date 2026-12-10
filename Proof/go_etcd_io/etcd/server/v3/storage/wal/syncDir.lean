/-
The proof of `Spec/go_etcd_io/etcd/server/v3/storage/wal/syncDir.lean` (as `fileutil.syncDir`'s: the same code), over `OpenDir`'s and
`Fsync`'s directory specs.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.wal.syncDir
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
variable [go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [os_sem : os.Assumptions] [go.BasicIntoValInj]

theorem go_etcd_io.etcd.server.v3.storage.wal.syncDir.wp_proof
    (wp_OpenDir : go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir.spec (GF := GF) (hG := hG))
    (wp_Fsync : go_etcd_io.etcd.client.pkg.v3.fileutil.Fsync.specDirS (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.server.v3.storage.wal.syncDir.spec (GF := GF) (hG := hG) := by
  intro p R j dq qc n
  wp_start as ⟨#Hinv, #Hsi, Hp, Hperm, #Hlb⟩
  wp_auto
  wp_apply wp_OpenDir p R j dq qc $$ [Hp Hperm] as %f %err ⟨Hp, Hperm, Hr⟩
  · iframe; (repeat' isplitl []) <;> (first | iassumption | iPkgInit)
  icases Hr with (⟨%fd, %herr, Hf, Hfd⟩ | ⟨%herr, -, #Hk, %hw⟩)
  · subst herr
    wp_auto
    wp_apply wp_Fsync f fd p (DFrac.own 1) R j .idle n $$ [Hf Hfd] as %e ⟨Hf, Hfd, He⟩
    · iframe; isplitl [] <;> try iassumption
      isplitl [] <;> iassumption
    icases He with (⟨%he, -, #Hk⟩ | ⟨%he, #Hc⟩)
    · cases e with
      | nil => exact absurd rfl he.1
      | ok i =>
        wp_auto
        wp_apply os.File.Close.wp_dirS f fd p j .idle $$ [Hf Hfd] as %e' -
        · iframe; iassumption
        iapply HΦ
        iframe
        ileft; isplitr
        · ipureintro; exact ⟨he.1, Or.inl fun h => he.2 h.on⟩
        iexact Hk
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
        iframe
        iright; isplitr
        · ipureintro; rfl
        iassumption
      · wp_apply os.File.Close.wp_dirS f fd p j .idle $$ [Hf Hfd] as %e' ⟨-, #Hk⟩
        · iframe; iassumption
        iapply HΦ
        iframe
        by_cases he' : e' = interface.nil
        · iright; isplitr
          · ipureintro; exact he'
          iassumption
        · ileft; isplitr
          · ipureintro; exact ⟨he', Or.inl hF⟩
          iexact Hk
  · obtain ⟨herr, rfl⟩ := herr
    cases err with
    | nil => exact absurd rfl herr
    | ok i =>
      wp_auto
      iapply HΦ
      iframe
      ileft; isplitr
      · ipureintro; exact ⟨herr, hw⟩
      iexact Hk

end proof

end EtcdGrove
end Perennial
