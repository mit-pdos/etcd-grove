/-
`(*etcdserverpb.AuthUserAddResponse).PbModelMergeFrom(src)` (#37 S4.3 batch B, by the S4.1 recipe): a frozen `src` (or nil) merged into a
`AuthUserAddResponse` being decoded (`authUserAddRespMergeC`: each present sub-message merged into the destination's,
allocated empty if nil, by its `PbModelMergeFrom`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserAddResponse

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
abbrev AuthUserAddResponse.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : AuthUserAddRespC) (src : Loc) (cs : AuthUserAddRespC),
  {{ authUserAddRespDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ authUserAddRespRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthUserAddResponse.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); authUserAddRespDecSt l (if src = null then c else authUserAddRespMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
