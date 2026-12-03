/-
`(*raftpb.ConfState).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`; #37 stage
S3d) on a `*ConfState` at `dq` holding exactly `c` (`csPtsCC`), its size cache in its `protobuf` invariant
(`pbMsg`, the cache mode `Any`): uncached, it returns `c`'s size (`csSize`, the length of its encoding
`csEncC`: each list element a tag and a varint, `AutoLeave` a tag and a varint, the unknown fields) and
stores the cache (size + 1, or 0 past `MaxInt32 - 1`) atomically; cached, it returns the cache minus one
if the cache is above 0, else recomputes as uncached, so nothing is claimed of its result. The size is
claimed only below `2^63` (the code sums in wrapping `int` arithmetic), as `ConfChange`'s. The message is
given back. Lean-first.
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
abbrev raftpb.ConfState.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (dq : DFrac) (c : CSC) (al : Bool) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ csPtsCC (GF := GF) l dq c al }}
    (App (Val (l @!! go.GoType.PointerType raftpb.ConfState.ty @!! go!"PbModelSize")) (Val #cached))
  {{ (n : w64), RET #n; csPtsCC l dq c al ∗ ⌜cached = false → csSize c < 2 ^ 63 → sint.Z n = csSize c⌝ }}

end spec

end EtcdGrove
end Perennial
