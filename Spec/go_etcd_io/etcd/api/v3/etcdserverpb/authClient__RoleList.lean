/-
`(*etcdserverpb.authClient).RoleList(ctx, in, opts...)` (`api/etcdserverpb/rpc_grpc.pb.go`, the generated
Auth stub; an auth query: #102 item 5). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvAuthQuery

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

/-- `c.RoleList(ctx, in, opts...)` on a stub on a connection to the server at `addr` (`authStubAt`),
for a metadata-indexed spec `Spec` the server registered for the method and the caller's `Φ` of the
reply at every metadata an attempt may deliver (persistent: a query changes nothing, and may be sent
any number of times):
`Invoke` of `"/etcdserverpb.Auth/RoleList"` with `grpc.StaticMethod()` before the options, into a new
response: the call's answer (`authReadOut`: the decoded reply and the run's `Φ` of it); the request
comes back. Its encoding is below `grpcMsgMax`. -/
abbrev etcdserverpb.authClient.RoleList.spec : Prop :=
  ∀ (ac conn : Loc) (addr : List GoString)
    (Spec : GrpcSpecMd (GF := GF) pbAuthRoleListRequest pbAuthRoleListResponse) (Φ : (pbAuthRoleListResponse (GF := GF)).M → IProp GF) (ctx : GoInterfaceOk) (om : GrpcMd)
    (cd : context.ContextDesc (IProp GF)) (inp : Loc) (m : (pbAuthRoleListRequest (GF := GF)).M)
    (opts : GoSlice) (vs : List GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ levelTok 0 ∗ (authStubAt ac conn ∗
      isEtcdConn conn addr ∗ isGrpcRpcsMd addr go!"/etcdserverpb.Auth/RoleList" Spec ∗
      metadata.outMD ctx om ∗ □ ▷ attemptPre conn om Spec m Φ ∗ ctxOk ctx cd ∗
      (pbAuthRoleListRequest (GF := GF)).send inp m ∗ opts ↦*□ vs ∗ callOptsOk vs ∗
      ⌜(pbAuthRoleListRequest (GF := GF)).wireLen m < grpcMsgMax⌝) }}
    (App (App (App (Val (ac @!! go.GoType.PointerType go_etcd_io.etcd.api.v3.etcdserverpb.authClient.ty @!! go!"RoleList"))
      (Val #(GoInterface.ok ctx))) (Val #inp)) (Val #opts))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ ((pbAuthRoleListRequest (GF := GF)).send inp m ∗ authReadOut pbAuthRoleListResponse Φ resp err) }}

end spec

end EtcdGrove
end Perennial
