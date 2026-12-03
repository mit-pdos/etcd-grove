/-
`(*raftpb.SnapshotMetadata).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`; #37
stage S3d) on a `*SnapshotMetadata` at `dq` holding exactly `m` (`smPtsCC`, its conf state at its content:
`csOptCC`), its size cache in its `protobuf` invariant (`pbMsg`, the cache mode `Any`): uncached, it
returns `m`'s size (`metaSize`, the length of `metaEncC m`: the conf state as a length-delimited record of
its size, by `ConfState.PbModelSize` uncached too, `Index`, `Term`, the unknown fields) and stores the
cache; cached, it returns the cache minus one if the cache is above 0, else recomputes with the conf
state's size cached too, so nothing is claimed of its result. The size is claimed only below `2^63`, as
`ConfChange`'s. The message is given back. Lean-first.
-/
module

public import Proof.go_etcd_io.raft.v3.PbEncLoop
public import Proof.go_etcd_io.raft.v3.PbSnapEnc

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- See the file header. -/
abbrev raftpb.SnapshotMetadata.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (dq : DFrac) (m : SnapMetaC) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ smPtsCC (GF := GF) l dq m }}
    (App (Val (l @!! go.GoType.PointerType raftpb.SnapshotMetadata.ty @!! go!"PbModelSize")) (Val #cached))
  {{ (n : w64), RET #n; smPtsCC l dq m ∗ ⌜cached = false → metaSize m < 2 ^ 63 → sint.Z n = metaSize m⌝ }}

end spec

end EtcdGrove
end Perennial
