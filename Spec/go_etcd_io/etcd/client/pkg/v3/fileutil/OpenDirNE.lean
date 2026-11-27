/-
`fileutil.OpenDir(path)` (dir_unix.go: `os.Open(path)`) of a directory in the tree's shared mode, with
**no error**: under `NoIoErr` and `NoMapLockErr` covering the path, which fits, `os.Open.wp_dirSNE`
(a failing `open(2)` of an existing directory fails only with `EINTR`, which `os.OpenFile` retries). For
`storage.syncSnapDir` (pr-nocrash etcd#22518, 2026-11-27), whose caller `OpenSnapshotBackend` has no
error case after its rename. Stated over every instance of the file extension (the binder at the head
of the triple, as bbolt's specs), so that the server's links, which have none, can state it. Proved in
`Proof/go_etcd_io/etcd/client/pkg/v3/fileutil/OpenDirNE.lean`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.PkgInit
public import GeneratedProof.go_etcd_io.etcd.client.pkg.v3.fileutil
public import Proof.os.NsS

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open Fs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]

/-- See the file header. -/
abbrev go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir.specNE : Prop :=
  ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] (Sio : IoSet) [FsStepSat (NoIoErr Sio)]
    [FsStepSat (NoMapLockErr Sio)] (p : GoString) (R : Roots) (j : Ino) (dq : DFrac) (qc : Qp),
  Sio.path p ∧ PathFits p →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ osInv (GF := GF) ∗
      osSharedInv (GF := GF) R ∗ osPathS (GF := GF) R p dq j ∗ osCallPerm (GF := GF) (callKey R p) qc }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir)) (Val #p))
  {{ (f : Loc) (err : GoInterface), RET (PairV #f #err); ⌜err = interface.nil⌝ ∗ osPathS R p dq j ∗
      osCallPerm (callKey R p) qc ∗
      ∃ fd : w64, os.ownFile f fd p (DFrac.own 1) ∗ osDirFdS fd j .idle }}

end spec

end EtcdGrove
end Perennial
