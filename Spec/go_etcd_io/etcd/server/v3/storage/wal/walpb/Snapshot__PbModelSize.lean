/-
`(*walpb.Snapshot).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`; #37 stage
S3d, 2026-12-03) on a frozen `*walpb.Snapshot` holding exactly `c` (`walSnapRoC`, its conf state frozen
too), its size cache in its `protobuf` invariant (`snapHidden`, raft's `pbMsg`, whose carrier at this type
is `False`: the flag is never set): uncached, it returns `c`'s size (`walSnapSize`, the length of
`snapEnc c`: `Index`, `Term`, the conf state as a length-delimited record of its size, by raft's
`ConfState.PbModelSize` uncached too, the unknown fields) and stores the cache; cached, it returns the
cache minus one if the cache is above 0, else recomputes with the conf state's size cached too, so nothing
is claimed of its result. The size is claimed only below `2^63`, as raft's `SnapshotMetadata`'s.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbSnapshotEnc

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open WalEnc

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]

/-- See the file header. -/
abbrev go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : WalSnapC) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ walSnapRoC (GF := GF) l c }}
    (App (Val (l @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
      @!! go!"PbModelSize")) (Val #cached))
  {{ (n : w64), RET #n; ⌜cached = false → walSnapSize c < 2 ^ 63 → sint.Z n = walSnapSize c⌝ }}

end spec

end EtcdGrove
end Perennial
