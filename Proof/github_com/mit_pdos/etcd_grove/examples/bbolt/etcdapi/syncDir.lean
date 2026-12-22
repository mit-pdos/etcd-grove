/-
Lean-first (no Rocq counterpart).

The proof of `syncDir` (W5): `os.Open(dir)`, with no error where `dir` fits (`os.Open.wp_proofDirSNE`), else maybe
the error, returned (`os.Open.wp_proofDirS`), the directory's `Sync`
(`os.File.Sync.specDirS`, taken as a callee: its error needs `¬ FsNoErrIno`, refuted by `FsNoErrOn (· = dir)`),
and the close with no error (`os.File.Close.wp_proofDirSNE`): `storage.syncDir`'s proof
(`Proof/go_etcd_io/etcd/server/v3/storage/syncDir.lean`) with `os.Open` in place of `fileutil.OpenDir`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.syncDir
public import Spec.os.File__SyncS
public import Proof.os.NsSNE
public import Proof.os.NsS
public import Proof.os.CloseNE

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open Fs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]

theorem syncDir.wp_proof
    (wp_Sync : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      os.File.Sync.specDirS (GF := GF) (hG := hG)) :
    syncDir.spec (GF := GF) (hG := hG) := by
  intro _ _ _ p R j dq qc n hne
  obtain ⟨Sio, hino, h1, h2, hpS⟩ := hne
  haveI := h1; haveI := h2
  have hino' : FsNoErrIno := ⟨Sio, hino, h1, h2, fun _ h => h.elim⟩
  wp_start as ⟨#Hinv, #Hsi, Hp, Hperm, #Hlb⟩
  wp_auto
  by_cases hfit : PathFits p
  · wp_apply os.Open.wp_proofDirSNE p R j dq qc ⟨Sio, hino, h1, h2, hpS⟩ hfit $$ [Hp Hperm]
      as %f %err ⟨Hp, Hperm, %fd, %herr, Hf, Hfd⟩
    · iframe; (repeat' isplitl []) <;> (first | iassumption | iPkgInit)
    subst herr
    wp_auto
    wp_apply wp_Sync f fd p (DFrac.own 1) R j .idle n $$ [Hf Hfd] as %e ⟨Hf, Hfd, He⟩
    · iframe; isplitl [] <;> try iassumption
      isplitl [] <;> iassumption
    icases He with (⟨%he, -⟩ | ⟨%he, #Hc⟩)
    · exact (he.2 hino').elim
    subst he
    wp_auto
    wp_apply os.File.Close.wp_proofDirSNE hino f fd p j .idle $$ [Hf Hfd]
    · iframe; iassumption
    iintro -
    wp_auto
    iapply HΦ
    iframe
    ileft
    iframe Hc
    ipureintro; rfl
  -- a path that does not fit: the open may fail (then the error), or succeed as above
  wp_apply os.Open.wp_proofDirS p R j dq qc $$ [Hp Hperm]
    as %f %err ⟨Hp, Hperm, Hr⟩
  · iframe; (repeat' isplitl []) <;> (first | iassumption | iPkgInit)
  icases Hr with (⟨%fd, %herr, Hf, -, Hfd⟩ | %herr)
  rotate_left
  · obtain ⟨hne, -⟩ := herr
    obtain ⟨e, rfl⟩ : ∃ e, err = GoInterface.ok e := by
      cases err with
      | nil => exact absurd rfl hne
      | ok e => exact ⟨e, rfl⟩
    wp_auto
    iapply HΦ
    iframe
    iright
    ipureintro; exact ⟨hne, hfit⟩
  subst herr
  wp_auto
  wp_apply wp_Sync f fd p (DFrac.own 1) R j .idle n $$ [Hf Hfd] as %e ⟨Hf, Hfd, He⟩
  · iframe; isplitl [] <;> try iassumption
    isplitl [] <;> iassumption
  icases He with (⟨%he, -⟩ | ⟨%he, #Hc⟩)
  · exact (he.2 hino').elim
  subst he
  wp_auto
  wp_apply os.File.Close.wp_proofDirSNE hino f fd p j .idle $$ [Hf Hfd]
  · iframe; iassumption
  iintro -
  wp_auto
  iapply HΦ
  iframe
  ileft
  iframe Hc
  ipureintro; rfl

end proof

end bbolt_etcdapi
end EtcdGrove
end Perennial
