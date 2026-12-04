/-
`(*etcdserverpb.AuthEnableResponse).PbModelMergeFrom(src)` (#37 S4.3 batch D, by the S4.1 recipe): a frozen `src` (or nil) merged into a
`AuthEnableResponse` being decoded (`authEnableRespMergeC`: each present sub-message merged into the destination's,
allocated empty if nil, by its `PbModelMergeFrom`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthEnableResponse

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
abbrev AuthEnableResponse.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : AuthEnableRespC) (src : Loc) (cs : AuthEnableRespC),
  {{ authEnableRespDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ authEnableRespRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthEnableResponse.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); authEnableRespDecSt l (if src = null then c else authEnableRespMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
