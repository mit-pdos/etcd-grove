/-
`fileutil.OpenDir(path)` (dir_unix.go): `os.Open(path)` of a directory, in the tree's shared mode:
`os.Open.wp_proofDirS`'s triple (a shared directory fd, idle, on the directory `j` at `path`). `Open` keeps
it as `w.dirFile` (S/wal.go:394). Proved in `Proof/go_etcd_io/etcd/client/pkg/v3/fileutil/OpenDir.lean`.
Lean-first.
-/
module

public import Spec.errors.ErrPred
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.PkgInit
public import GeneratedProof.go_etcd_io.etcd.client.pkg.v3.fileutil
public import Proof.os.NsS
public import Proof.errors.ErrKnown
public import Spec.os.StatAbove
public import GooseLang.Ext.Fs.FsNoErr

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open Fs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.client.pkg.v3.fileutil.Assumptions]

/-- See the file header. -/
abbrev go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir.spec : Prop :=
  ∀ (p : GoString) (R : Roots) (j : Ino) (dq : DFrac) (qc : Qp),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ osInv (GF := GF) ∗ osSharedInv (GF := GF) R ∗ osPathS (GF := GF) R p dq j ∗
      osCallPerm (GF := GF) (callKey R p) qc }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir)) (Val #p))
  {{ (f : Loc) (err : GoInterface), RET (PairV #f #err); osPathS R p dq j ∗ osCallPerm (callKey R p) qc ∗
      ((∃ fd : w64, ⌜err = interface.nil⌝ ∗ os.ownFile f fd p (DFrac.own 1) ∗
          osDirFdS fd j .idle) ∨
       ⌜err ≠ interface.nil ∧ f = null⌝ ∗ fmtErrorOkOrNil err ∗ osErrKnown err) }}

/-- `OpenDir(p)` of the directory `j` **with no error**: where the file system cannot fail on `p`
(`FsNoErrOn (· = p)`) and `p` fits, `nil` and the directory's fd (`os.Open.wp_proofDirSNE`: the open's only
failure is `EINTR`, which `os.OpenFile` retries). -/
abbrev go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir.specNE : Prop :=
  ∀ (p : GoString) (R : Roots) (j : Ino) (dq : DFrac) (qc : Qp),
  FsNoErrOn (· = p) → PathFits p →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ osInv (GF := GF) ∗ osSharedInv (GF := GF) R ∗ osPathS (GF := GF) R p dq j ∗
      osCallPerm (GF := GF) (callKey R p) qc }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir)) (Val #p))
  {{ (f : Loc) (err : GoInterface), RET (PairV #f #err); osPathS R p dq j ∗ osCallPerm (callKey R p) qc ∗
      ∃ fd : w64, ⌜err = interface.nil⌝ ∗ os.ownFile f fd p (DFrac.own 1) ∗ osDirFdS fd j .idle }}

/-- `OpenDir(p)` of a strict ancestor of a root (`os.AboveRoot`): an fd of a directory outside the
roots' trees (`osOutFd`: only `Sync` and `Close` on it), or an error (2026-11-13, the extension's
`Open` outside case). -/
abbrev go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir.specAboveRoot : Prop :=
  ∀ (p : GoString) (R : Roots),
  os.AboveRoot R p →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ osInv (GF := GF) ∗ osSharedInv (GF := GF) R ∗ osAboveInv (GF := GF) }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir)) (Val #p))
  {{ (f : Loc) (err : GoInterface), RET (PairV #f #err);
      ((∃ fd : w64, ⌜err = interface.nil⌝ ∗ os.ownFile f fd p (DFrac.own 1) ∗ osOutFd fd) ∨
       ⌜err ≠ interface.nil ∧ f = null⌝ ∗ fmtErrorOk err) }}

/-- `specAboveRoot` with any predicate `E` of the error in the place of `fmtErrorOk`: at `fmtErrorOk` it is `specAboveRoot`, at
`errReadable` its error is one a program can read (`Spec/errors/ErrReadable.lean`; p2-su-err). -/
abbrev go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir.specAboveRootErr (E : GoInterface → IProp GF) : Prop :=
  ∀ (p : GoString) (R : Roots),
  os.AboveRoot R p →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ osInv (GF := GF) ∗ osSharedInv (GF := GF) R ∗ osAboveInv (GF := GF) }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.OpenDir)) (Val #p))
  {{ (f : Loc) (err : GoInterface), RET (PairV #f #err);
      ((∃ fd : w64, ⌜err = interface.nil⌝ ∗ os.ownFile f fd p (DFrac.own 1) ∗ osOutFd fd) ∨
       ⌜err ≠ interface.nil ∧ f = null⌝ ∗ E err) }}

end spec

end EtcdGrove
end Perennial
