/-
`fsyncSnapDir(dir)` (`server/etcdserver/api/snap/db.go:127-136`; the snapshotter's `fsyncDir` field,
`snapshotterRO`): `fileutil.OpenDir(dir)`, `fileutil.Fsync` of it, the deferred `Close`: `storage.syncDir`'s code but
for the `defer`, and its spec (`Spec/.../storage/syncDir.lean`), in the tree's shared mode: where the file system
cannot fail on `dir` and `dir` fits, `nil`, and every entry the log had when the caller knew its length is committed
(`osLogLb n` to `osCommitLb n`). (#102 item 12, 2026-12-22; until then an opaque body with no claim.) Proved,
`Proof/.../snap/fsyncSnapDir.lean`. Lean-first.
-/
module

public import GeneratedProof.go_etcd_io.etcd.server.v3.etcdserver.api.snap
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Base
public import Proof.go_etcd_io.etcd.client.pkg.v3.fileutil.PkgInit
public import Proof.path.filepath.PkgInit
public import Proof.os.NsS
public import Spec.os.StatAbove
public import GooseLang.Ext.Fs.FsNoErr

@[expose] public section

set_option linter.unusedSectionVars false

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
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.snap.Assumptions]

/-- See the file header. -/
abbrev snap.fsyncSnapDir.spec : Prop :=
  ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
    (p : GoString) (R : Roots) (j : Ino) (dq : DFrac) (qc : Qp) (n : Nat),
  FsNoErrOn (· = p) → PathFits p →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.snap ∗
      osInv (GF := GF) ∗ osSharedInv (GF := GF) R ∗ osPathS (GF := GF) R p dq j ∗
      osCallPerm (GF := GF) (callKey R p) qc ∗ osLogLb (GF := GF) n }}
    (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.snap.fsyncSnapDir)) (Val #p))
  {{ RET #GoInterface.nil; osPathS R p dq j ∗ osCallPerm (callKey R p) qc ∗ osCommitLb n }}

end spec

end EtcdGrove
end Perennial
