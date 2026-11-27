/-
`snap.Snapshotter.ReleaseDBSnapshot(id)` (`etcdserver/api/snap/db.go`, added by etcd-io/etcd#22046):
the index `id` deleted from the snapshotter's pending-apply set, under its lock
(`s.pendingDBsMu.Lock(); defer s.pendingDBsMu.Unlock(); delete(s.pendingDBs, id)`). Translated with
its body and proved (pr-nocrash etcd#22046, 2026-11-27; `storage.OpenSnapshotBackend` calls it after
its rename). Lean-first (no Rocq counterpart); the vocabulary is `Proof/.../snap/Defs.lean`
(`isSnapshotter`, whose `snapPendingRO` is the lock and the map).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Defs
public import GeneratedProof.go_etcd_io.etcd.server.v3.etcdserver.api.snap
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Init

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI snap

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `ss.ReleaseDBSnapshot(id)`, `ss` a snapshotter (of any directory): returns, nothing else
changed that a spec sees (the pending-apply set is no spec's: `snapPendingRO`). It does not panic:
the lock is the snapshotter's (`isSnapshotter`), and `delete` of a `uint64` key from a map
`New` made is safe. -/
abbrev snap.Snapshotter.ReleaseDBSnapshot.spec : Prop :=
  ∀ (ss : Loc) (sd : GoString) (id : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.snap ∗
      isSnapshotter (GF := GF) ss sd }}
    (App (Val (ss @!! go.GoType.PointerType
        _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.snap.Snapshotter.ty @!!
        go!"ReleaseDBSnapshot")) (Val #id))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
