/- Lean-first (no Rocq counterpart).

The proof of `Spec/go_etcd_io/etcd/server/v3/storage/wal/syncDirNE.lean`, over `fileutil.OpenDir`'s no-error
spec, `fileutil.Fsync`'s directory spec (its error needs `¬ FsNoErrIno`) and the close of a directory fd
with no error (`os.File.Close.wp_proofDirSNE`): `storage.syncDir.wp_proof`'s text
(`Proof/go_etcd_io/etcd/server/v3/storage/syncDir.lean`), the code being the same.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.wal.syncDirNE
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
variable [go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [os_sem : os.Assumptions] [go.BasicIntoValInj]

theorem go_etcd_io.etcd.server.v3.storage.wal.syncDir.wp_proofNE
    (wp_OpenDir : go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir.specNE (GF := GF) (hG := hG))
    (wp_Fsync : go_etcd_io.etcd.client.pkg.v3.fileutil.Fsync.specDirS (GF := GF) (hG := hG)) :
    go_etcd_io.etcd.server.v3.storage.wal.syncDir.specNE (GF := GF) (hG := hG) := by
  intro p R j dq qc n hne hfit
  have hon : FsNoErrOn (· = p) := hne.on
  obtain ⟨Sio, hino, h1, h2, -⟩ := hne
  haveI := h1; haveI := h2
  have hino' : FsNoErrIno := ⟨Sio, hino, h1, h2, fun _ h => h.elim⟩
  wp_start as ⟨#Hinv, #Hsi, Hp, Hperm, #Hlb⟩
  wp_auto
  wp_apply wp_OpenDir p R j dq qc hon hfit $$ [Hp Hperm]
    as %f %err ⟨Hp, Hperm, %fd, %herr, Hf, Hfd⟩
  · iframe; (repeat' isplitl []) <;> (first | iassumption | iPkgInit)
  subst herr
  wp_auto
  wp_apply wp_Fsync f fd p (DFrac.own 1) R j .idle n $$ [Hf Hfd] as %e ⟨Hf, Hfd, He⟩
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
  iexact Hc

end proof

end EtcdGrove
end Perennial
