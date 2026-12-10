/-
`fileutil.syncDir(dir)` (fileutil.go:93-104): `OpenDir(dir)`, `Fsync` of it, `Close`, in the tree's shared
mode, with a spine to the directory `j` at `dir` (a fraction) and a call permission fraction. A success
commits every entry the log had when the caller knew its length (`osLogLb n` to `osCommitLb n`): the
F-N2 parent fsync of `TouchDirAll`, `Create`'s `dir.tmp` fsync. The fd is closed on every path. An error
only where the file system can fail or `dir` does not fit (`¬ FsNoErr ∨ ¬ PathFits dir`, #85 A6.1). Proved
in `Proof/go_etcd_io/etcd/client/pkg/v3/fileutil/syncDir.lean`. Lean-first (W4).
-/
module

public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.PkgInit
public import GeneratedProof.go_etcd_io.etcd.client.pkg.v3.fileutil
public import Proof.os.NsS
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
abbrev go_etcd_io.etcd.client.pkg.v3.fileutil.syncDir.spec : Prop :=
  ∀ (p : GoString) (R : Roots) (j : Ino) (dq : DFrac) (qc : Qp) (n : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
      osInv (GF := GF) ∗ osSharedInv (GF := GF) R ∗ osPathS (GF := GF) R p dq j ∗
      osCallPerm (GF := GF) (callKey R p) qc ∗ osLogLb (GF := GF) n }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.syncDir)) (Val #p))
  {{ (err : GoInterface), RET #err; fmtErrorOkOrNil err ∗ osPathS R p dq j ∗ osCallPerm (callKey R p) qc ∗
      (⌜err ≠ interface.nil ∧ (¬ FsNoErr ∨ ¬ PathFits p)⌝ ∨ ⌜err = interface.nil⌝ ∗ osCommitLb n) }}

/-- `syncDir(p)` of a strict ancestor of a root (`os.AboveRoot`): any error, nothing changed: `OpenDir`
gives an fd of a directory outside the roots' trees (the extension's `Open` outside case, 2026-11-13,
pending the user's review), whose `Sync` claims nothing. A hypothesis of `TouchDirAll`'s proof, whose
final loop syncs the parent of every directory its `Exist` loop found missing, the root's parent
included when `Stat` of the root failed. Proved: `syncDir.wp_proofAboveRoot`. -/
abbrev go_etcd_io.etcd.client.pkg.v3.fileutil.syncDir.specAboveRoot : Prop :=
  ∀ (p : GoString) (R : Roots),
  os.AboveRoot R p →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
      osInv (GF := GF) ∗ osSharedInv (GF := GF) R ∗ osAboveInv (GF := GF) }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.syncDir)) (Val #p))
  {{ (err : GoInterface), RET #err; fmtErrorOkOrNil err }}

end spec

end EtcdGrove
end Perennial
