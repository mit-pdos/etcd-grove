/-
`(*raftpb.Snapshot).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`; #37 stage S3d)
on a `*Snapshot` at `dq` holding exactly `s` (`ownSnapCC`, its metadata at its content: `smOptCC`), its
size cache in its `protobuf` invariant (`pbMsg`, the cache mode `Any`): uncached, it returns `s`'s size
(`snapSize`, the length of `snapEncC s`: `Data` as a length-delimited record, the metadata as one of its
size, by `SnapshotMetadata.PbModelSize` uncached too, the unknown fields) and stores the cache; cached, it
returns the cache minus one if the cache is above 0, else recomputes with the metadata's size cached too,
so nothing is claimed of its result. The size is claimed only below `2^63`, as `ConfChange`'s. The message
is given back. Lean-first.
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
abbrev raftpb.Snapshot.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (dq : DFrac) (s : SnapC) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ ownSnapCC (GF := GF) l dq s }}
    (App (Val (l @!! go.GoType.PointerType raftpb.Snapshot.ty @!! go!"PbModelSize")) (Val #cached))
  {{ (n : w64), RET #n; ownSnapCC l dq s ∗ ⌜cached = false → snapSize s < 2 ^ 63 → sint.Z n = snapSize s⌝ }}

end spec

end EtcdGrove
end Perennial
