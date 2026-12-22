/-
`(*etcdserverpb.authClient).RoleRevokePermission(ctx, in, opts...)` (`api/etcdserverpb/rpc_grpc.pb.go`, the generated
Auth stub; translated for the auth plan's E2h). Lean-first (no Rocq counterpart).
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

/-- `c.RoleRevokePermission(ctx, in, opts...)` on a stub on a connection to the server at `addr` (`authStubAt`),
for a metadata-indexed spec `Spec` the server registered for the method (since the auth-mode
merge's 5b, 2026-10-29) and the caller's `Φ` at every metadata an attempt may deliver
(`adminReqPre`: persistent, or with scalar options ordinary, on a one-attempt connection or given back after a refusal):
`Invoke` of `"/etcdserverpb.Auth/RoleRevokePermission"` with `grpc.StaticMethod()` before the options, into a new
response: the call's answer (`authCallOut`, the run's `Φ`); the request comes back. Its
encoding is below `grpcMsgMax` (2026-10-30: grpc marshals before it checks a size,
`grpcInvokerOk`). -/
abbrev etcdserverpb.authClient.RoleRevokePermission.spec : Prop :=
  ∀ (ac conn : Loc) (addr : List GoString)
    (Spec : GrpcSpecMd (GF := GF) pbAuthRoleRevokePermissionRequest pbAuthRoleRevokePermissionResponse) (Φ : Unit → IProp GF) (ctx : GoInterfaceOk) (om : GrpcMd)
    (cd : context.ContextDesc (IProp GF)) (inp : Loc) (m : (pbAuthRoleRevokePermissionRequest (GF := GF)).M)
    (opts : GoSlice) (vs : List GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ levelTok 0 ∗ (authStubAt ac conn ∗
      isEtcdConn conn addr ∗ isGrpcRpcsMd addr go!"/etcdserverpb.Auth/RoleRevokePermission" Spec ∗
      metadata.outMD ctx om ∗ adminReqPre conn addr vs (fun Ψ => attemptPre conn om Spec m (fun _ => Φ ()) Ψ) ∗ ctxOk ctx cd ∗
      (pbAuthRoleRevokePermissionRequest (GF := GF)).send inp m ∗ opts ↦*□ vs ∗ callOptsOk vs ∗
      ⌜(pbAuthRoleRevokePermissionRequest (GF := GF)).wireLen m < grpcMsgMax⌝) }}
    (App (App (App (Val (ac @!! go.GoType.PointerType go_etcd_io.etcd.api.v3.etcdserverpb.authClient.ty @!! go!"RoleRevokePermission"))
      (Val #(GoInterface.ok ctx))) (Val #inp)) (Val #opts))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ ((pbAuthRoleRevokePermissionRequest (GF := GF)).send inp m ∗ authCallOut Φ resp err) }}

end spec

end EtcdGrove
end Perennial
