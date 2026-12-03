/-
`(*etcdserverpb.AuthUserRevokeRoleRequest).PbModelClone()` (#37 S4.3 batch D, by the S4.1 recipe; `proto.Clone`): a nil receiver returned as is;
a frozen one (`authUserRevokeRoleReqRoC`) merged into a new `AuthUserRevokeRoleRequest{}`, which then holds exactly its content, owned
(`authUserRevokeRoleReqOwnC`). Lean-first.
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
abbrev AuthUserRevokeRoleRequest.PbModelClone.spec : Prop :=
  ∀ (l : Loc) (c : AuthUserRevokeRoleReqC),
  {{ (⌜l = null⌝ ∨ authUserRevokeRoleReqRoC (GF := GF) l c) }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.AuthUserRevokeRoleRequest.ty @!! go!"PbModelClone")) (Val #()))
  {{ (i : GoInterface), RET #i;
      if l = null then ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.AuthUserRevokeRoleRequest.ty) #l⌝
      else ∃ l' : Loc, ⌜i = interface.mkOk (go.GoType.PointerType etcdserverpb.AuthUserRevokeRoleRequest.ty) #l'⌝ ∗
        authUserRevokeRoleReqOwnC l' c }}

end spec

end EtcdGrove
end Perennial
