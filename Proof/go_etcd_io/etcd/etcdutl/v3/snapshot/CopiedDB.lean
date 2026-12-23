/- The restored image at snapDir/db supplies the plain backend's file claim. -/
module
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBbolt
public import GooseLang.Ext.Fs.NoErrSpecsOpenDir

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.restore
open Iris Iris.BI Iris.ProofMode Fs backend

/-- The directory probe is longer than the database name. -/
theorem dbPathFits (sd : GoString) (htouch : PathFits (child sd go!".touch")) :
    PathFits (child sd go!"db") := by
  apply pathFits_child (pathFits_of_child htouch).2 (by decide)
  have h := htouch.1
  simp [child] at h
  simp
  omega

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [ExtSemantics Fs.fsExt] [FsSemOk] [HasExt Fs.fsExt]

/-- Both the inode and the path are those obtained after the deferred close.
The caller can split the path and call permission before this step. -/
theorem copiedDB_fileHolds (sd : GoString) (R : Roots) (dir ino : Ino) (dq : DFrac) (qc : Qp)
    (dd : NamesH) (D : Data) (hne : FsNoErr) (htouch : PathFits (child sd go!".touch"))
    (hi : dd.cur !! go!"db" = some (.file ino)) :
    osInv (GF := GF) ∗ osSharedInv R ∗ osPathS R sd dq dir ∗ osCallPerm (callKey R sd) qc ∗
      osNames dir (.only [go!"db"]) (.own 1) dd ∗ bbolt.fileHoldsM ino D ⊢
      fileHolds (child sd go!"db") D := by
  obtain ⟨Sio, hino, hio, hlock, hpath⟩ := hne
  letI : FsNoErrAll := ⟨Sio, hino, hpath, hio, hlock⟩
  iintro ⟨#Hinv, #Hsh, Hd, Hc, Hn, Hf⟩
  iapply fileAt_fileHolds
  unfold fileAt
  rw [onFs_eq]
  iunfold fileAtF
  iexists ino
  iframe Hf
  iunfold nameAtF
  iexists R, sd, go!"db", dq, dir, qc, dd
  iframe Hinv Hsh Hd Hc Hn
  ipureintro
  exact ⟨rfl, by decide, hi, dbPathFits sd htouch⟩

end Perennial.EtcdGrove.restore
