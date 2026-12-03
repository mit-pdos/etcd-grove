/-
`(*raftpb.HardState).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`; #37
stage S3d) on a frozen hard state holding exactly `c` (`hsRoC`, the registered instance's `roC`; its size
cache in the hard state's `protobuf` invariant, `pbMsg`, with the flag whose carrier is `HardState`'s three
frozen scalars, `PbLevelCells.lean`): uncached, it returns `c`'s size (`hsSize`, the length of `hsEnc c`)
when it fits an `int`, stores the cache (size + 1) atomically and leaves the hard state fresh (`hsFresh`:
the flag set to the size); cached, it returns the cache minus one if the cache is above 0, else
recomputes as uncached, so the result is the size only for a caller holding the witness (`fr`). As
`raftpb.Entry`'s (until 2026-12-03 the cache mode `Any`, no witness, under the premise `hsSize c < 2^63`;
ledger 2026-12-03). Lean-first.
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
  ∀ (l : Loc) (c : WalHsC) (cached fr : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ hsRoC (GF := GF) l c ∗
      (if fr then hsFresh l c else True) }}
    (App (Val (l @!! go.GoType.PointerType raftpb.HardState.ty @!! go!"PbModelSize")) (Val #cached))
  {{ (n : w64), RET #n; ⌜(cached = false ∨ fr = true) → hsSize c < 2 ^ 63 → sint.Z n = hsSize c⌝ ∗
      (⌜cached = false ∧ hsSize c < 2 ^ 63⌝ -∗ hsFresh l c) }}

end spec

end EtcdGrove
end Perennial
