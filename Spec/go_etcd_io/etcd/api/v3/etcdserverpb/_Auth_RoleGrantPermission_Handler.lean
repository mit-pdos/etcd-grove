/-
`etcdserverpb._Auth_RoleGrantPermission_Handler(srv, ctx, dec, interceptor)` (`api/etcdserverpb/rpc_grpc.pb.go`,
the generated server-side handler of the Auth service's `RoleGrantPermission`; translated for the auth plan's E3za,
as the KV service's for unit P3b). Lean-first (no Rocq counterpart); the vocabulary is
`Proof/google_golang_org/grpc/InvGrpc.lean`.
-/
module

public import Proof.google_golang_org.grpc.InvGrpc
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.UnaryHandlerT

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
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

/-- **`_Auth_RoleGrantPermission_Handler(srv, ctx, dec, interceptor)`** for a service value `srv` whose type
implements `AuthServer` (a method-set fact) and whose `RoleGrantPermission` meets `Spec` with the resource `S` and the interceptors' resources `Rs`, which the chain lends the call (per-type stage B3), given
what it owns of the decoded request (`grpcHandlerOwnOkMd`, at the run's metadata), for messages whose types are
`*AuthRoleGrantPermissionRequest`/`*AuthRoleGrantPermissionResponse` (a zero `*AuthRoleGrantPermissionRequest` is the request's blank), under the chain `ics` of transparent interceptors with
their resources `Rs`, for requests with `Q` (which the decoded request has;
`srvInterceptorsOk`, given `grpcSrvChainAll ics interceptor`), with grpc's
`dec` for the request at `m` and `Spec` at the run's incoming metadata: decodes a new `*AuthRoleGrantPermissionRequest` and runs `srv.RoleGrantPermission`
through the chain; the resources come back, and on success the response (as `any`) is at some
`m'` with `Φ m'`. -/
abbrev etcdserverpb._Auth_RoleGrantPermission_Handler.spec : Prop :=
  ∀ (Req Rep : ProtoMsg GF) (Spec : GrpcSpecMd Req Rep) (srv : GoInterfaceOk) (S : IProp GF)
    (ics : List GoFunc) (Rs : List (IProp GF)) (Q : GoInterface → IProp GF) (T : GoInterfaceOk → IProp GF) (m : Req.M)
    (Φ : Rep.M → IProp GF) (Ψe : GoString → IProp GF)
    (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (dec ui : GoFunc),
  Req.ty = etcdserverpb.AuthRoleGrantPermissionRequest.ty → Rep.ty = etcdserverpb.AuthRoleGrantPermissionResponse.ty →
  go.typeSetContains srv.ty etcdserverpb.AuthServer.ty = true →
  (∀ l m', Rep.send l m' ⊢ □ Rep.send l m') →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      (□ ∀ l : Loc, l ↦ (zero_val etcdserverpb.AuthRoleGrantPermissionRequest) -∗ Req.blank l) ∗
      grpcHandlerOwnOkMdT #(methods srv.ty go!"RoleGrantPermission" srv.v) iprop(S ∗ [∗list] R ∈ Rs, R) Spec T ∗
      srvInterceptorsOkT Q (respQr Rep) T ics Rs ∗
      (□ ∀ l : Loc, Req.recv l m -∗
        Q (interface.mkOk (go.GoType.PointerType etcdserverpb.AuthRoleGrantPermissionRequest.ty) #l)) ∗
      S ∗ ([∗list] R ∈ Rs, R) ∗ context.isContext ci cd ∗ grpcRunCtxW ci ∗ T ci ∗ grpcDecOk dec Req m ∗
      grpcSrvChainAll ics ui ∗ grpcSpecAt Spec ci m Φ Ψe }}
    (methodHandlerCall (@! etcdserverpb._Auth_RoleGrantPermission_Handler) #(GoInterface.ok srv)
      #(GoInterface.ok ci) dec ui)
  {{ (resp err : GoInterface), RET (PairV #resp #err); S ∗ ([∗list] R ∈ Rs, R) ∗
      (⌜err = GoInterface.nil⌝ -∗ ∃ (l : Loc) (m' : Rep.M),
        ⌜resp = interface.mkOk (go.GoType.PointerType Rep.ty) #l⌝ ∗ Rep.send l m' ∗ Φ m') ∗
      handlerErrOut Ψe err ∗ go_etcd_io.etcd.cache.v3.srvErrOk err }}

end spec

end EtcdGrove
end Perennial
