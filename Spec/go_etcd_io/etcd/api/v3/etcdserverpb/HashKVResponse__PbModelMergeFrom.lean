/-
`(*etcdserverpb.HashKVResponse).PbModelMergeFrom(src)` (#37 S4.3 batch I, by the S4.1 recipe): a frozen `src` (or nil) merged into a
`HashKVResponse` being decoded (`hashKVRespMergeC`: each present sub-message merged into the destination's,
allocated empty if nil, by its `PbModelMergeFrom`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbHashKVResponse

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
abbrev HashKVResponse.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : HashKVRespC) (src : Loc) (cs : HashKVRespC),
  {{ hashKVRespDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ hashKVRespRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.HashKVResponse.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); hashKVRespDecSt l (if src = null then c else hashKVRespMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
