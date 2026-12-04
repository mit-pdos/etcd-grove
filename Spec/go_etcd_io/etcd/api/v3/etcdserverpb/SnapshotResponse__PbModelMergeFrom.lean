/-
`(*etcdserverpb.SnapshotResponse).PbModelMergeFrom(src)` (#37 S4.3 batch I, `LeaseGrantResponse`'s with its `TTL` the bytes `Blob`): a frozen `src` (or nil) merged into a
`SnapshotResponse` being decoded (`snapshotRespMergeC`: each present sub-message merged into the destination's,
allocated empty if nil, by its `PbModelMergeFrom`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbSnapshotResponse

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
abbrev SnapshotResponse.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : SnapshotRespC) (src : Loc) (cs : SnapshotRespC),
  {{ snapshotRespDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ snapshotRespRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.SnapshotResponse.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); snapshotRespDecSt l (if src = null then c else snapshotRespMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
