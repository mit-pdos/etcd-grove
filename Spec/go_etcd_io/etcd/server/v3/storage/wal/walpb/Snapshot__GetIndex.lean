/-
`snap.GetIndex()` (record.pb.go, translated) of a frozen `*walpb.Snapshot` (`walSnapIdTerm`,
`WalDisk.lean`): its index. Proved in
`Proof/go_etcd_io/etcd/server/v3/storage/wal/walpb/Snapshot__GetIndex.lean`. W5 of
`notes/wal-fsext-plan.md` (`selectWALFiles`); Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.WalDisk
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbSnapshotOwn

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open WalEnc

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]

/-- See the file header. -/
abbrev go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.spec : Prop :=
  ∀ (sp : Loc) (s : w64 × w64),
  {{ walSnapIdTerm (GF := GF) sp s }}
    (App (Val (sp @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty @!! go!"GetIndex")) (Val #()))
  {{ RET #s.1; True }}

/-- **On an owned snapshot** (`snapOwnAny`; 2026-12-12, pbfrac): its index (`0` unset), the snapshot given
back. -/
abbrev go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.specOwned : Prop :=
  ∀ (sp : Loc) (c : WalSnapC),
  {{ snapOwnAny (GF := GF) sp c }}
    (App (Val (sp @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty @!! go!"GetIndex")) (Val #()))
  {{ RET #(c.index.getD (W64 0)); snapOwnAny sp c }}


/-- **On an owned snapshot, its conf state pointer pinned** (`snapOwnAnyAt pc`; 2026-12-12, pinsnap, ledger
2026-12-12 G8): `specOwned` (its existential form, derived). -/
abbrev go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.GetIndex.specOwnedAt : Prop :=
  ∀ (pc sp : Loc) (c : WalSnapC),
  {{ snapOwnAnyAt (GF := GF) pc sp c }}
    (App (Val (sp @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty @!! go!"GetIndex")) (Val #()))
  {{ RET #(c.index.getD (W64 0)); snapOwnAnyAt pc sp c }}

end spec

end EtcdGrove
end Perennial
