/-
`storage.syncSnapDir(dir)` (`server/storage/backend.go`, added by etcd-io/etcd#22518): `fileutil.OpenDir(dir)`,
`fileutil.Fsync` of it, its `Close` deferred; `OpenSnapshotBackend` calls it on the snapshot directory
after renaming the received snapshot's database onto the backend's path, so that the rename is durable.
Lean-first (pr-nocrash etcd#22518, 2026-11-27; no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.InvOpen
public import GeneratedProof.go_etcd_io.etcd.server.v3.storage

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI backend

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]

/-- `syncSnapDir(d)` of the directory holding a free name `d/b` (`fileFree`, the claim on the name,
which carries the directory's spine and a share of its call permission; `os.Rename`'s post for the
renamed file's old name): `nil`, the claim back. No error: the directory exists (the spine) and the
file semantics fails no call (`theFs`'s `FsNoErrAll`), so `OpenDir` succeeds (a failing `open(2)` is
`EINTR`, retried) and so does the directory's `fsync(2)`. What the sync makes durable is not stated:
no spec of the server's backend files speaks of crashes yet. -/
abbrev storage.syncSnapDir.spec : Prop :=
  ∀ (d b : GoString), NameOk b →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      fileFree (GF := GF) (Fs.child d b) }}
    (App (Val (@! go_etcd_io.etcd.server.v3.storage.syncSnapDir)) (Val #d))
  {{ (err : GoInterface), RET #err; ⌜err = GoInterface.nil⌝ ∗ fileFree (Fs.child d b) }}

end spec

end EtcdGrove
end Perennial
