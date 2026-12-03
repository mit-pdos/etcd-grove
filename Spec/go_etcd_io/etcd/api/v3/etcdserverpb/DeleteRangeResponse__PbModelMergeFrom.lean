/-
`(*etcdserverpb.DeleteRangeResponse).PbModelMergeFrom(src)` (#37 S4.3, by the S4.1 recipe): a frozen `src` (or nil) merged into a
`DeleteRangeResponse` being decoded (`delRangeRespMergeC`: each present sub-message merged into the destination's,
allocated empty if nil, by its `PbModelMergeFrom`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbDeleteRangeResponse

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
abbrev DeleteRangeResponse.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : DelRangeRespC) (src : Loc) (cs : DelRangeRespC),
  {{ delRangeRespDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ delRangeRespRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.DeleteRangeResponse.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); delRangeRespDecSt l (if src = null then c else delRangeRespMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
