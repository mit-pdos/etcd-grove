/-
`(*etcdserverpb.AuthDisableResponse).PbModelMergeFrom(src)` (#37 S4.3 batch D, by the S4.1 recipe): a frozen `src` (or nil) merged into a
`AuthDisableResponse` being decoded (`authDisableRespMergeC`: each present sub-message merged into the destination's,
allocated empty if nil, by its `PbModelMergeFrom`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthDisableResponse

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
abbrev AuthDisableResponse.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : AuthDisableRespC) (src : Loc) (cs : AuthDisableRespC),
  {{ authDisableRespDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ authDisableRespRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthDisableResponse.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); authDisableRespDecSt l (if src = null then c else authDisableRespMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
