/-
`(*clientv3.authClient).UserAdd` (`client/v3/auth.go`; translated for the auth plan's E2h). Lean-first
(no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvAuthConn
public import Proof.go_etcd_io.etcd.client.v3.InvRefund
public import Proof.go_etcd_io.etcd.client.v3.AuthUserAddCodec

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `auth.UserAdd(ctx, ...)` on the client's `*authClient` over a connection to `addr`
(`authObjAtC`): `auth.remote.UserAdd(ctx, &pb.AuthUserAddRequest{Name: name, Password: password, Options:
&authpb.UserAddOptions{NoPassword: false}}, auth.callOpts...)`, the error through `ContextError`: the call's answer (`authCallOut`), for
a spec `Spec` the server registered for the method and the caller's
`adminPre (fun Ψ => attemptPre conn om Spec m Q Ψ)` (persistent, or ordinary and given back after a refusal) (`metadata.outMD ci om`) at the request's model `m`. The strings it sends total at most `2 ^ 30`
bytes (`strsSizeOk`; 2026-10-30: the request's encoding is below `grpcMsgMax`). -/
abbrev authClient.UserAdd.spec : Prop :=
  ∀ (api conn : Loc) (addr : List GoString) (ci : GoInterfaceOk) (om : GrpcMd) (cd : context.ContextDesc (IProp GF))
    (name pw : GoString)
    (Spec : GrpcSpecMd (GF := GF) pbAuthUserAddRequestU pbAuthUserAddResponse) (Q : Unit → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (authObjAtC api conn addr ∗
      ctxOk ci cd ∗ ctxErrClient ci cd ∗ isGrpcRpcsMd addr go!"/etcdserverpb.Auth/UserAdd" Spec ∗
      metadata.outMD ci om ∗ adminPre (fun Ψ => attemptPre conn om Spec (⟨name, pw⟩ : UserAddW) Q Ψ) ∗
      ⌜strsSizeOk [name, pw]⌝) }}
    (App (App (App (Val (api @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.authClient.ty @!! go!"UserAdd")) (Val #(GoInterface.ok ci))) (Val #name)) (Val #pw))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ (authCallOut Q resp err) }}

end spec

end EtcdGrove
end Perennial
