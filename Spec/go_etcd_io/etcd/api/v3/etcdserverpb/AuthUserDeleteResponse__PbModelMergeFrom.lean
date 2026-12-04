/-
`(*etcdserverpb.AuthUserDeleteResponse).PbModelMergeFrom(src)` (#37 S4.3 batch D, by the S4.1 recipe): a frozen `src` (or nil) merged into a
`AuthUserDeleteResponse` being decoded (`authUserDeleteRespMergeC`: each present sub-message merged into the destination's,
allocated empty if nil, by its `PbModelMergeFrom`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserDeleteResponse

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
abbrev AuthUserDeleteResponse.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : AuthUserDeleteRespC) (src : Loc) (cs : AuthUserDeleteRespC),
  {{ authUserDeleteRespDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ authUserDeleteRespRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthUserDeleteResponse.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); authUserDeleteRespDecSt l (if src = null then c else authUserDeleteRespMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
