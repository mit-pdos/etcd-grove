/-
`(*etcdserverpb.MoveLeaderResponse).PbModelMergeFrom(src)` (#37 S4.3 batch D, by the S4.1 recipe): a frozen `src` (or nil) merged into a
`MoveLeaderResponse` being decoded (`moveLeaderRespMergeC`: each present sub-message merged into the destination's,
allocated empty if nil, by its `PbModelMergeFrom`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMoveLeaderResponse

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
abbrev MoveLeaderResponse.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : MoveLeaderRespC) (src : Loc) (cs : MoveLeaderRespC),
  {{ moveLeaderRespDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ moveLeaderRespRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.MoveLeaderResponse.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); moveLeaderRespDecSt l (if src = null then c else moveLeaderRespMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
