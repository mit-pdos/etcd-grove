/-
`(*etcdserverpb.RangeResponse).PbModelMerge(src)` (`proto.Merge`'s dispatch, the protobuf model) at a source
of the same type: a frozen `*RangeResponse` `src` (as `PbModelSelf` gives it, an `interface{}` of dynamic type
`*RangeResponse`) merged into a `RangeResponse` being merged into (`rangeRespDecSt`, as
`PbModelMergeFrom`'s spec), `rangeRespMergeC`; it returns `true` (the type assertion succeeds). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeResponse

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
abbrev RangeResponse.PbModelMerge.spec : Prop :=
  ∀ (l : Loc) (c : RangeRespC) (src : Loc) (cs : RangeRespC),
  {{ rangeRespDecSt (GF := GF) l c ∗ rangeRespRoC src cs }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.RangeResponse.ty @!! go!"PbModelMerge"))
      (Val #(interface.mkOk (go.GoType.PointerType etcdserverpb.RangeResponse.ty) #src)))
  {{ RET #true; rangeRespDecSt l (rangeRespMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
