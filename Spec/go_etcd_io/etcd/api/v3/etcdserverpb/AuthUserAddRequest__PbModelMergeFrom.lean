/-
`(*etcdserverpb.AuthUserAddRequest).PbModelMergeFrom(src)` (#37 S4.3 batch F, by the S4.1 recipe): a frozen `src` (or nil) merged into a
`AuthUserAddRequest` being decoded (`authUserAddReqMergeC`: each present sub-message merged into the destination's,
allocated empty if nil, by its `PbModelMergeFrom`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserAddRequest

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
abbrev AuthUserAddRequest.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : AuthUserAddReqC) (src : Loc) (cs : AuthUserAddReqC),
  {{ authUserAddReqDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ authUserAddReqRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthUserAddRequest.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); authUserAddReqDecSt l (if src = null then c else authUserAddReqMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
