/-
`(*raftpb.HardState).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`; #37
stage S3d) on a frozen hard state holding exactly `c` (`hsRoC`, the registered instance's `roC`), in
the cache mode `Any` (`PbCache.lean`: the size cache is in the hard state's `protobuf` invariant,
`pbMsg`, and nothing is known of it): uncached, it returns `c`'s size (`hsSize`, the length of
`hsEnc c`) and stores the cache (size + 1) atomically; cached, it returns the cache minus one if the
cache is above 0, else recomputes as uncached, so nothing is claimed of its result. As
`raftpb.Entry`'s. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.RaftModel.PbHardStateEnc

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.raftpb.Assumptions]

/-- See the file header. -/
abbrev raftpb.HardState.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (c : WalHsC) (cached : Bool), hsSize c < 2 ^ 63 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ hsRoC (GF := GF) l c }}
    (App (Val (l @!! go.GoType.PointerType raftpb.HardState.ty @!! go!"PbModelSize")) (Val #cached))
  {{ (n : w64), RET #n; ⌜cached = false → sint.Z n = hsSize c⌝ }}

end spec

end EtcdGrove
end Perennial
