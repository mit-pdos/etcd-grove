/-
`(*raftpb.ConfChangeSingle).PbModelSize(cached)` (the protobuf model's size method, `pbmodel_gen.go`; #37 stage
S3d) on a `*ConfChangeSingle` at `dq` holding exactly `c` (`ccsPtsC`, `PbConfChangeEnc.lean`), its size cache in its
`protobuf` invariant (`pbMsg`, the cache mode `Any`: nothing is known of it): uncached, it returns `c`'s
size (`ccsSize`, the length of its encoding) and stores the cache (size + 1, or 0 past
`MaxInt32 - 1`) atomically; cached, it returns the cache minus one if the cache is above 0, else
recomputes as uncached, so nothing is claimed of its result. A size of `2^63` or more wraps
(Go's `int` additions), without a panic: the result is claimed only below. The message is given back.
As `Entry`'s, without its size premise. Lean-first.
-/
module

public import Proof.go_etcd_io.raft.v3.PbConfChangeEnc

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
abbrev raftpb.ConfChangeSingle.PbModelSize.spec : Prop :=
  ∀ (l : Loc) (dq : DFrac) (c : CCSC) (cached : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.sync.atomic ∗ ccsPtsC (GF := GF) l dq c }}
    (App (Val (l @!! go.GoType.PointerType raftpb.ConfChangeSingle.ty @!! go!"PbModelSize")) (Val #cached))
  {{ (n : w64), RET #n; ccsPtsC l dq c ∗ ⌜cached = false → ccsSize c < 2 ^ 63 → sint.Z n = ccsSize c⌝ }}

end spec

end EtcdGrove
end Perennial
