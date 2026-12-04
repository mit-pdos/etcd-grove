/-
`(*etcdserverpb.AuthUserRevokeRoleRequest).PbModelMergeFrom(src)` (#37 S4.3 batch D, by the S4.1 recipe; protobuf-go's `mergePointer`): a frozen
`src` (or nil) merged into a `AuthUserRevokeRoleRequest` being decoded (`authUserRevokeRoleReqDecSt`): each non-zero field of `src`
overwrites (the bytes copied), `src`'s unknown fields appended (`authUserRevokeRoleReqMergeC`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAuthUserRevokeRoleRequest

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
abbrev AuthUserRevokeRoleRequest.PbModelMergeFrom.spec : Prop :=
  ∀ (l : Loc) (c : AuthUserRevokeRoleReqC) (src : Loc) (cs : AuthUserRevokeRoleReqC),
  {{ authUserRevokeRoleReqDecSt (GF := GF) l c ∗ (⌜src = null⌝ ∨ authUserRevokeRoleReqRoC src cs) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthUserRevokeRoleRequest.ty @!! go!"PbModelMergeFrom"))
      (Val #src))
  {{ RET #(); authUserRevokeRoleReqDecSt l (if src = null then c else authUserRevokeRoleReqMergeC c cs) }}

end spec

end EtcdGrove
end Perennial
