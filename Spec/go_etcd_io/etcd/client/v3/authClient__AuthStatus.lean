/-
`(*clientv3.authClient).AuthStatus` (`client/v3/auth.go`; an auth query: #102 item 5). Lean-first
(no Rocq counterpart).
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

/-- `auth.AuthStatus(ctx, ...)` on the client's `*authClient` over a connection to `addr`
(`authObjAtC`): `auth.remote.AuthStatus(ctx, &pb.AuthStatusRequest{}, auth.callOpts...)`, the error through `ContextError`: the call's answer (`authReadOut`:
the decoded reply and the run's `Q` of it), for a spec `Spec` the server registered for the method and the caller's
persistent `attemptPre conn om Spec m Q` (a query changes nothing: any number of attempts), at the request's model `m`. -/
abbrev authClient.AuthStatus.spec : Prop :=
  ∀ (api conn : Loc) (addr : List GoString) (ci : GoInterfaceOk) (om : GrpcMd) (cd : context.ContextDesc (IProp GF))
    (Spec : GrpcSpecMd (GF := GF) pbAuthStatusRequest pbAuthStatusResponse) (Q : (pbAuthStatusResponse (GF := GF)).M → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ (authObjAtC api conn addr ∗
      ctxOk ci cd ∗ ctxErrClient ci cd ∗ isGrpcRpcsMd addr go!"/etcdserverpb.Auth/AuthStatus" Spec ∗
      metadata.outMD ci om ∗ □ ▷ attemptPre conn om Spec (⟨[]⟩ : EtcdPb.AuthStatusReqC) Q) }}
    (App (Val (api @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.authClient.ty @!! go!"AuthStatus")) (Val #(GoInterface.ok ci)))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ (authReadOut pbAuthStatusResponse Q resp err) }}

end spec

end EtcdGrove
end Perennial
