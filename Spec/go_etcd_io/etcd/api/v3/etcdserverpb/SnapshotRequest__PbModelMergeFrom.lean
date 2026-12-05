/-
`(*etcdserverpb.SnapshotRequest).PbModelMergeFrom(src)` (#37 S4.3 batch D, by the S4.1 recipe; protobuf-go's `mergePointer`): a frozen
`src` (or nil) merged into a `SnapshotRequest` being decoded (`snapshotReqDecSt`): each non-zero field of `src`
overwrites (the bytes copied), `src`'s unknown fields appended (`snapshotReqMergeC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbSnapshotRequest

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev SnapshotRequest.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : SnapshotReqC) (src : Loc) (cs : SnapshotReqC),
  {{ snapshotReqDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ snapshotReqRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.SnapshotRequest.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); snapshotReqDecSt l (if src = null then c else snapshotReqMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
