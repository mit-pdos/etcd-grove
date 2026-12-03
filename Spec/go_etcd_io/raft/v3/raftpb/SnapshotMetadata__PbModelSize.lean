/-
`(*raftpb.SnapshotMetadata).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`; #37
stage S3d) on a `*SnapshotMetadata` at `dq` holding exactly `m` (`smPtsCC`, its conf state at its content:
`csOptCC`), its size cache in its `protobuf` invariant (`pbMsg`, with the size cache's flag, whose carrier is
the metadata's frozen fields with its conf state's, `PbLevelCells.lean`): it returns `m`'s size (`metaSize`,
the length of `metaEncC m`: the conf state as a length-delimited record of its size, by
`ConfState.PbModelSize` at the same `cached`, `Index`, `Term`, the unknown fields). Uncached it recomputes and
stores the cache (size + 1, or 0 past `MaxInt32 - 1`) atomically, which makes a frozen metadata (`dq = □`)
fresh for good (`smFresh`: its flag and its conf state's); cached, it returns the cache minus one if the cache
is above 0, else recomputes with the conf state's size cached too, so **a cached call needs the witness**
(`cached = true → fr = true`): without it the conf state's cache may be stale and the recompute would store a
wrong size after another thread's uncached pass set the flag (`notes/decisions.md`, "raft's `pbMsg` with a
size-cache flag"; ledger 2026-12-03). The size is claimed only below `2^63` (the code sums in wrapping `int`
arithmetic). The message is given back. Lean-first.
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
  ∀ (l : Loc) (dq : DFrac) (m : SnapMetaC) (cached fr : Bool), (cached = true → fr = true) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ smPtsCC (GF := GF) l dq m ∗
      (if fr then smFresh l m else True) }}
    (App (Val (l @!! go.GoType.PointerType raftpb.SnapshotMetadata.ty @!! go!"PbModelSize")) (Val #cached))
  {{ (n : w64), RET #n; smPtsCC l dq m ∗ ⌜metaSize m < 2 ^ 63 → sint.Z n = metaSize m⌝ ∗
      (⌜cached = false ∧ dq = DFrac.discard ∧ metaSize m < 2 ^ 63⌝ -∗ smFresh l m) }}

end spec

end EtcdGrove
end Perennial
