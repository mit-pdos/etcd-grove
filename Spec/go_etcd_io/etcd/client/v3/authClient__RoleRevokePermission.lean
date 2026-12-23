/-
`(*clientv3.authClient).RoleRevokePermission` (`client/v3/auth.go`; translated for the auth plan's E2h). Lean-first
(no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvAuthAdmin
public import Proof.go_etcd_io.etcd.client.v3.InvOnce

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

/-- `auth.RoleRevokePermission(ctx, ...)` on the client's `*authClient` over a connection to `addr`
(`authObjAtC`): `auth.remote.RoleRevokePermission(ctx, &pb.AuthRoleRevokePermissionRequest{Role: role, Key:
[]byte(key), RangeEnd: []byte(rangeEnd)}, auth.callOpts...)`, the error through `ContextError`: the call's
answer (`authCallOut`), for a spec `Spec` the server registered for the method and the caller's
`adminPre conn addr (fun Ψ => attemptPre conn om Spec m Q Ψ)` (persistent, or ordinary on a one-attempt connection or given back after a refusal) (`metadata.outMD ci om`) at the request's model `m`. The strings it sends total
at most `2 ^ 30` bytes (`strsSizeOk`; the request's encoding is below `grpcMsgMax`, and the key and range end
shorter than a slice's bound). -/
abbrev authClient.RoleRevokePermission.spec : Prop :=
  ∀ (api conn : Loc) (addr : List GoString) (ci : GoInterfaceOk) (om : GrpcMd) (cd : context.ContextDesc (IProp GF))
    (role key rangeEnd : GoString)
    (Spec : GrpcSpecMd (GF := GF) pbAuthRoleRevokePermissionRequest pbAuthRoleRevokePermissionResponse) (Q : Unit → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (authObjAtC api conn addr ∗
      ctxOk ci cd ∗ ctxErrClient ci cd ∗ isGrpcRpcsMd addr go!"/etcdserverpb.Auth/RoleRevokePermission" Spec ∗
      metadata.outMD ci om ∗ adminPre conn addr (fun Ψ => attemptPre conn om Spec (⟨role, key, rangeEnd, []⟩ : EtcdPb.AuthRoleRevokePermissionReqC) (fun _ => Q ()) Ψ) ∗
      ⌜strsSizeOk [role, key, rangeEnd]⌝) }}
    (App (App (App (App (Val (api @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.authClient.ty @!! go!"RoleRevokePermission")) (Val #(GoInterface.ok ci))) (Val #role)) (Val #key)) (Val #rangeEnd))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ (authCallOut Q resp err) }}

end spec

end EtcdGrove
end Perennial
