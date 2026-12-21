/-
Proof of `Spec/go_etcd_io/etcd/api/v3/etcdserverpb/_Auth_UserChangePassword_Handler.lean` (#101 item 6, the authAdmin workload). Lean-first
(no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb._Auth_UserChangePassword_Handler
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.UnaryHandlerLemmas

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

/-- The generated handler of `Auth.UserChangePassword`: decode a `*AuthUserChangePasswordRequest`, call `srv.UserChangePassword` (directly or
through the interceptor chain, with `info.FullMethod = "/etcdserverpb.Auth/UserChangePassword"`), as every
generated unary handler (`wp_unaryHandlerOwnMd`; the build checks that this handler's body is
`unaryHandlerImpl` at these arguments). -/
theorem etcdserverpb._Auth_UserChangePassword_Handler.wp_proof :
    etcdserverpb._Auth_UserChangePassword_Handler.spec (GF := GF) (hG := hG) :=
  wp_unaryHandlerOwnMd etcdserverpb._Auth_UserChangePassword_Handler etcdserverpb.AuthServer.ty
    etcdserverpb.AuthUserChangePasswordRequest.ty etcdserverpb.AuthUserChangePasswordResponse.ty go!"UserChangePassword" go!"/etcdserverpb.Auth/UserChangePassword"
    (by decide)

end proof

end EtcdGrove
end Perennial
