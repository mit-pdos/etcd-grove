/-
`syncParentDir(path)` (`backend.go:1174`; defrag landing 2a, 2026-12-18): `fileutil.OpenDir` of
`filepath.Dir(path)`, `fileutil.Fsync` of it, `Close` (on both paths). The same code as `fileutil.syncDir`,
of the parent of `path`: its spec is `fileutil.syncDir.spec`'s, of the directory `d` of `path = child d b`
(`b` a name) but for the error, which can be read (`errReadable`), in the tree's shared mode, with a share of the directory's path and of its call permission,
given back. A success commits every entry the log had when the caller knew its length (`osLogLb n` to
`osCommitLb n`): after `os.Rename(tdbp, dbp)`, the rename made durable. The caller, `finishDefrag`, holds
`dbp`'s claim (`bPathQ`: `dbp = child d b`, `NameOk b`, `osPathS R d dq J`, `osCallPerm (callKey R d) qc`).
Proved in `Proof/go_etcd_io/etcd/server/v3/storage/backend/syncParentDir.lean`. Lean-first (no Rocq
counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.Base
public import Proof.os.NsS
public import Spec.errors.ErrReadable

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Fs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- See the file header. -/
abbrev backend.syncParentDir.spec : Prop :=
  ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
    (d b : GoString) (R : Roots) (j : Ino) (dq : DFrac) (qc : Qp) (n : Nat),
  NameOk b →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      osInv (GF := GF) ∗ osSharedInv (GF := GF) R ∗ osPathS (GF := GF) R d dq j ∗
      osCallPerm (GF := GF) (callKey R d) qc ∗ osLogLb (GF := GF) n }}
    (App (Val (@! go_etcd_io.etcd.server.v3.storage.backend.syncParentDir)) (Val #(child d b)))
  {{ (err : GoInterface), RET #err; errReadableOrNil err ∗ osPathS R d dq j ∗ osCallPerm (callKey R d) qc ∗
      (⌜err ≠ interface.nil⌝ ∨ ⌜err = interface.nil⌝ ∗ osCommitLb n) }}

end spec

end EtcdGrove
end Perennial
