/-
`walpb.ValidateSnapshotForWrite(e)` (record.go:45-56, translated) of a frozen snapshot (`walSnapAt`)
whose conf state is non-nil unless its index is 0: `nil` (its `Term` and `Index` pointers are
non-nil, `walSnapAt`'s content). Proved in
`Proof/go_etcd_io/etcd/server/v3/storage/wal/walpb/ValidateSnapshotForWrite.lean`.
W4 of `notes/wal-fsext-plan.md` (`SaveSnapshot`'s callee); Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.Defs
public import Proof.go_etcd_io.etcd.server.v3.storage.WalDisk
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbSnapshotOwn

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]

/-- See the file header. -/
abbrev go_etcd_io.etcd.server.v3.storage.wal.walpb.ValidateSnapshotForWrite.spec : Prop :=
  ∀ (Mr : WalEnc.WalMarshal) (sp : Loc) (sm : SnapshotMetadataM) (al cs : Bool),
  (sm.Index' = W64 0 ∨ cs = true) →
  {{ walSnapAt (GF := GF) Mr sp sm al cs }}
    (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.walpb.ValidateSnapshotForWrite)) (Val #sp))
  {{ RET #GoInterface.nil; True }}

/-- **On an owned snapshot** (`walSnapOwnAt`; 2026-12-12, pbfrac): the same, the snapshot given back. -/
abbrev go_etcd_io.etcd.server.v3.storage.wal.walpb.ValidateSnapshotForWrite.specOwned : Prop :=
  ∀ (Mr : WalEnc.WalMarshal) (sp : Loc) (sm : SnapshotMetadataM) (al cs : Bool),
  (sm.Index' = W64 0 ∨ cs = true) →
  {{ walSnapOwnAt (GF := GF) Mr sp sm al cs }}
    (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.walpb.ValidateSnapshotForWrite)) (Val #sp))
  {{ RET #GoInterface.nil; walSnapOwnAt (GF := GF) Mr sp sm al cs }}


/-- **On an owned snapshot, its conf state pointer pinned** (`walSnapOwnAtP Mr pc`; 2026-12-12, pinsnap, ledger
2026-12-12 G8): `specOwned` (its existential form, derived). -/
abbrev go_etcd_io.etcd.server.v3.storage.wal.walpb.ValidateSnapshotForWrite.specOwnedAt : Prop :=
  ∀ (Mr : WalEnc.WalMarshal) (pc sp : Loc) (sm : SnapshotMetadataM) (al cs : Bool),
  (sm.Index' = W64 0 ∨ cs = true) →
  {{ walSnapOwnAtP (GF := GF) Mr pc sp sm al cs }}
    (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.walpb.ValidateSnapshotForWrite)) (Val #sp))
  {{ RET #GoInterface.nil; walSnapOwnAtP (GF := GF) Mr pc sp sm al cs }}

end spec

end EtcdGrove
end Perennial
