/-
`etcdserverpb._Lease_LeaseTimeToLive_Handler(srv, ctx, dec, interceptor)` (`api/etcdserverpb/rpc_grpc.pb.go`,
the generated server-side handler of the Lease service's `LeaseTimeToLive`; translated for the closed lease example, `notes/lease-ex-plan.md`; the server
end of the gRPC boundary). Lean-first (no Rocq counterpart); the vocabulary is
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

/-- **`_Lease_LeaseTimeToLive_Handler(srv, ctx, dec, interceptor)`** for a service value `srv` whose type
implements `LeaseServer` (a method-set fact) and whose `LeaseTimeToLive` meets `Spec` with the resource `S` and the interceptors' resources `Rs`, which the chain lends the call (per-type stage B3)
(`grpcHandlerOkMd`: at the run's incoming metadata; auth-lease S4, 2026-11-16, as `LeaseRevoke`'s, for
the metadata-indexed read specs; a plain spec is `GrpcSpec.md`'s), for messages whose types are `*LeaseTimeToLiveRequest`/`*LeaseTimeToLiveResponse` (a zero
`*LeaseTimeToLiveRequest` is the request's blank), under the chain `ics` of transparent interceptors with
their resources `Rs`, for requests with `Q` (which the decoded request has;
`srvInterceptorsOk`, given `grpcSrvChainAll ics interceptor`), with grpc's
`dec` for the request at `m` and `Spec` of the run's metadata at `m` and `Φ`: decodes a new `*LeaseTimeToLiveRequest` and runs `srv.LeaseTimeToLive`
through the chain; the resources come back, and on success the response (as `any`) is at some
`m'` with `Φ m'`. -/
abbrev etcdserverpb._Lease_LeaseTimeToLive_Handler.spec : Prop :=
  ∀ (Req Rep : ProtoMsg GF) (Spec : GrpcSpecMd Req Rep) (srv : GoInterfaceOk) (S : IProp GF)
    (ics : List GoFunc) (Rs : List (IProp GF)) (Q : GoInterface → IProp GF) (T : GoInterfaceOk → IProp GF) (m : Req.M)
    (Φ : Rep.M → IProp GF) (Ψe : GoString → IProp GF)
    (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (dec ui : GoFunc),
  Req.ty = etcdserverpb.LeaseTimeToLiveRequest.ty → Rep.ty = etcdserverpb.LeaseTimeToLiveResponse.ty →
  go.typeSetContains srv.ty etcdserverpb.LeaseServer.ty = true →
  (∀ l m', Rep.send l m' ⊢ □ Rep.send l m') →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      (□ ∀ l : Loc, l ↦ (zero_val etcdserverpb.LeaseTimeToLiveRequest) -∗ Req.blank l) ∗
      grpcHandlerOkMdT #(methods srv.ty go!"LeaseTimeToLive" srv.v) iprop(S ∗ [∗list] R ∈ Rs, R) Spec T ∗
      srvInterceptorsOkT Q (respQr Rep) T ics Rs ∗
      (□ ∀ l : Loc, Req.recv l m -∗
        Q (interface.mkOk (go.GoType.PointerType etcdserverpb.LeaseTimeToLiveRequest.ty) #l)) ∗
      S ∗ ([∗list] R ∈ Rs, R) ∗ context.isContext ci cd ∗ grpcRunCtxW ci ∗ T ci ∗ grpcDecOk dec Req m ∗
      grpcSrvChainAll ics ui ∗ grpcSpecAt Spec ci m Φ Ψe }}
    (methodHandlerCall (@! etcdserverpb._Lease_LeaseTimeToLive_Handler) #(GoInterface.ok srv)
      #(GoInterface.ok ci) dec ui)
  {{ (resp err : GoInterface), RET (PairV #resp #err); S ∗ ([∗list] R ∈ Rs, R) ∗
      (⌜err = GoInterface.nil⌝ -∗ ∃ (l : Loc) (m' : Rep.M),
        ⌜resp = interface.mkOk (go.GoType.PointerType Rep.ty) #l⌝ ∗ Rep.send l m' ∗ Φ m') ∗
      handlerErrOut Ψe err ∗ go_etcd_io.etcd.cache.v3.srvErrOk err }}

end spec

end EtcdGrove
end Perennial
