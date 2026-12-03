/-
`(*raftpb.ConfChangeV2).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`; #37 stage
S3d) on a `*ConfChangeV2` at `dq` holding exactly `c` (`cc2PtsC`, `PbConfChangeEnc.lean`), its size cache in its
`protobuf` invariant (`pbMsg`, the cache mode `Any`: nothing is known of it): uncached, it returns `c`'s
size (`cc2Size`, the length of its encoding), each change's by its own `PbModelSize` (uncached too) and stores the cache (size + 1, or 0 past
`MaxInt32 - 1`) atomically; cached, it returns the cache minus one if the cache is above 0, else
recomputes as uncached, so nothing is claimed of its result. The size is claimed only below `2^63` (the
code sums in wrapping `int` arithmetic), as `ConfChange`'s. The message is given back.
(#37 S5, 2026-12-03, ledger) Uncached and below `2^63`, it is given back with each change's size cache
fresh (`cc2PtsCF … true`, `PbConfChangeV2Enc.lean`): each change is frozen, so its own uncached size sets
its flag (`ConfChangeSingle.PbModelSize`); what lets a cached `PbModelAppend` after it succeed
(`proto.Marshal`). Lean-first.
-/
module

public import Proof.go_etcd_io.raft.v3.PbConfChangeV2Enc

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
abbrev raftpb.ConfChangeV2.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (dq : DFrac) (c : CC2C) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ cc2PtsC (GF := GF) l dq c }}
    (App (Val (l @!! go.GoType.PointerType raftpb.ConfChangeV2.ty @!! go!"PbModelSize")) (Val #cached))
  {{ (n : w64), RET #n; cc2PtsCF l dq c (decide (cached = false ∧ cc2Size c < 2 ^ 63)) ∗
      ⌜cached = false → cc2Size c < 2 ^ 63 → sint.Z n = cc2Size c⌝ }}

end spec

end EtcdGrove
end Perennial
