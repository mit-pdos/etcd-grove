/- Lean-first (no Rocq counterpart).

The proof of `Spec/go_etcd_io/etcd/client/pkg/v3/fileutil/syncDirNE.lean`: `syncDir.lean`'s proof where the
file system cannot fail: `OpenDir.specNE`, `Fsync.specDirS` (its error arm carries `¬ FsNoErrIno`) and
`os.File.Close.wp_proofDirSNE`.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.syncDirNE
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir
public import Spec.go_etcd_io.etcd.client.pkg.v3.fileutil.FsyncS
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

theorem go_etcd_io.etcd.client.pkg.v3.fileutil.syncDir.wp_proofNE
    (wp_OpenDir : go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir.specNE (GF := GF) (hG := hG))
    (wp_Fsync : go_etcd_io.etcd.client.pkg.v3.fileutil.Fsync.specDirS (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.client.pkg.v3.fileutil.syncDir.specNE (GF := GF) (hG := hG) := by
  intro p R j dq qc n hNE hfit
  obtain ⟨Sio, hino, h1, h2, -⟩ := id hNE
  haveI := h1; haveI := h2
  wp_start as ⟨#Hinv, #Hsi, Hp, Hperm, #Hlb⟩
  wp_auto
  wp_apply wp_OpenDir p R j dq qc hNE.on hfit $$ [Hp Hperm] as %f %err ⟨Hp, Hperm, %fd, %herr, Hf, Hfd⟩
  · iframe; (repeat' isplitl []) <;> iassumption
  subst herr
  wp_auto
  wp_apply wp_Fsync f fd p (DFrac.own 1) R j .idle n $$ [Hf Hfd] as %e ⟨Hf, Hfd, He⟩
  · iframe; isplitl [] <;> try iassumption
    isplitl [] <;> iassumption
  icases He with (⟨%he, -, -⟩ | ⟨%he, #Hc⟩)
  · exact absurd (FsNoErr.on hNE) he.2
  subst he
  wp_auto
  wp_apply os.File.Close.wp_proofDirSNE hino f fd p j .idle $$ [Hf Hfd]
  · iframe; iassumption
  iintro -
  wp_auto
  iapply HΦ
  iframe
  iassumption

end proof

end EtcdGrove
end Perennial
