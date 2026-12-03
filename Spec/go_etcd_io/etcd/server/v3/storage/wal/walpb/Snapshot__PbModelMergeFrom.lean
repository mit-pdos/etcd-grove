/-
`(*walpb.Snapshot).PbModelMergeFrom(src)` (the protobuf model's merge, `pbmodel_gen.go`; #37 stage S3d,
2026-12-03): merges a frozen `*walpb.Snapshot` holding `cs` (`walSnapRoC`), or nil, into the snapshot at
`l` being decoded (`wsnapDecSt`, owned whole): `Index` and `Term` overwritten if set (each a fresh
cell), a set conf state merged into the destination's (allocated if nil) by raft's
`ConfState.PbModelMergeFrom`, the unknown fields appended (`wsnapMergeC`); a nil `src` changes nothing.
What `PbModelClone` runs on a fresh snapshot. As raft's `SnapshotMetadata`'s. Lean-first.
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
abbrev go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : WalSnapC) (src : Loc) (cs : WalSnapC),
  {{ wsnapDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ walSnapRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.walpb.Snapshot.ty
      @!! go!"PbModelMergeFrom")) (Val #src))
  {{ RET #(); wsnapDecSt l (if src = null then c else wsnapMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
