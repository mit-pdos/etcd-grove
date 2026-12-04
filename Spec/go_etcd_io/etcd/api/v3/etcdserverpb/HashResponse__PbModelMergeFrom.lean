/-
`(*etcdserverpb.HashResponse).PbModelMergeFrom(src)` (#37 S4.3 batch I, by the S4.1 recipe): a frozen `src` (or nil) merged into a
`HashResponse` being decoded (`hashRespMergeC`: each present sub-message merged into the destination's,
allocated empty if nil, by its `PbModelMergeFrom`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbHashResponse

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
abbrev HashResponse.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : HashRespC) (src : Loc) (cs : HashRespC),
  {{ hashRespDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ hashRespRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.HashResponse.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); hashRespDecSt l (if src = null then c else hashRespMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
