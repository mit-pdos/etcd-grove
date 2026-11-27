/-
`newSnapshot` (the backend, `backend.go`; etcd-io/etcd#21776, which moved the body of
`backend.Snapshot` after its `b.db.Begin(false)` into it, for `SnapshotDefragmented` to share).
`newSnapshot(lg, tx)`: two channels `stopc` and `donec` made, `tx.Size()` read, and a goroutine
started that warns through `lg` while the snapshot stays open (until `stopc` closes), then observes
`snapshotTransferSec` and closes `donec`; the `snapshot` value `{tx, stopc, donec}` returned.
Lean-first (no Rocq counterpart); the vocabulary is `InvSnapshot.lean`.

The pre: the logger valid (`zapLoggerOk`, the goroutine's `Warn`) and bbolt's read transaction
`tx` (`txLive`, for `Size`, given back). The post: the two channels as broadcast channels, with
`stopc`'s close right (`.Pending`), what `backend.Snapshot` puts in the snapshot's invariant
(`snapAt`); the goroutine holds `donec`'s.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvSnapshot

@[expose] public section

set_option linter.iris.dupNamespace false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.backend backend

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- `newSnapshot(lg, tx)`: the snapshot value over `tx` with two fresh broadcast channels, `stopc`'s
close right returned (see the file header). -/
abbrev backend.newSnapshot.spec : Prop :=
  ∀ (lg tx : Loc) (γd : DBNames) (D : Data),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      zapLoggerOk lg ∗ txLive tx γd 1 (bbolt.TxView.ro D) }}
    (App (App (Val (@! newSnapshot)) (Val #lg)) (Val #tx))
  {{ (sc dc : GoChan) (γsc γdc : ChanNames), RET #(snapshot.mk tx sc dc);
      txLive tx γd 1 (bbolt.TxView.ro D) ∗
      ownBroadcastChan sc γsc iprop(True) .Pending ∗
      ownBroadcastChan sc γsc iprop(True) .Unknown ∗ ownBroadcastChan dc γdc iprop(True) .Unknown }}

end spec

end EtcdGrove
end Perennial
