/-
`(*etcdserverpb.AuthUserRevokeRoleResponse).PbModelMergeFrom(src)` (#37 S4.3 batch D, by the S4.1 recipe): a frozen `src` (or nil) merged into a
`AuthUserRevokeRoleResponse` being decoded (`authUserRevokeRoleRespMergeC`: each present sub-message merged into the destination's,
allocated empty if nil, by its `PbModelMergeFrom`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserRevokeRoleResponse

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
abbrev AuthUserRevokeRoleResponse.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : AuthUserRevokeRoleRespC) (src : Loc) (cs : AuthUserRevokeRoleRespC),
  {{ authUserRevokeRoleRespDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ authUserRevokeRoleRespRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthUserRevokeRoleResponse.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); authUserRevokeRoleRespDecSt l (if src = null then c else authUserRevokeRoleRespMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
