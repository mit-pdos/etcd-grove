/-
`etcdserverpb._Lease_LeaseKeepAlive_Handler(srv, stream)` (`api/etcdserverpb/rpc_grpc.pb.go`, the
generated server-side handler of the Lease service's bidirectional keep-alive stream:
`srv.(LeaseServer).LeaseKeepAlive(&grpc.GenericServerStream[LeaseKeepAliveRequest,
LeaseKeepAliveResponse]{ServerStream: stream})`; #90 E2's keep-alive served chain, 2026-12-13, as
`_Watch_Watch_Handler`'s). Lean-first (no Rocq counterpart); the vocabulary is
`Proof/google_golang_org/grpc/InvGrpcStream.lean`.
-/
module

public import Proof.google_golang_org.grpc.InvGrpcStream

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

/-- **`_Lease_LeaseKeepAlive_Handler(srv, stream)`** for a service value `srv` whose type implements
`LeaseServer` (a method-set fact) and whose `LeaseKeepAlive` meets `Spec` with the client's content `Up`
and the resource `S` (`grpcStreamHandlerOk`, on the wrapped server end), for messages whose types
are `*LeaseKeepAliveRequest`/`*LeaseKeepAliveResponse` (a fresh `new(LeaseKeepAliveRequest)` is a message the receiver owns),
on a raw server end `stream` of a fresh stream with a weak context (`srvRawStreamIsW`, k8s 7f-4
item 7; both tokens at `[]`, its
auxiliary name unset: `streamAuxTok`) with the specification at the run's incoming metadata,
`grpcStreamSpecAt Spec ci γ Dn` (metadata-indexed, G2; at the metadata the context carries, perheap 1b), and `S`: wraps the stream and runs `srv.LeaseKeepAlive` on it; returns the handler's error, one grpc's `status` takes (`srvErrOk`, `grpcStreamHandlerOk`'s; premise fixes 7), and `S` (per-type stage B3: the handler returns its resource). -/
abbrev etcdserverpb._Lease_LeaseKeepAlive_Handler.spec : Prop :=
  ∀ (Req Rep : StreamMsg GF) (Up : Nat → Req.M → IProp GF) (Spec : GrpcMd → StreamSpec Rep)
    (srv : GoInterfaceOk) (S : IProp GF) (γ : StreamNames) (Dn : Nat → Rep.M → IProp GF)
    (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (st : GoInterface),
  Req.ty = etcdserverpb.LeaseKeepAliveRequest.ty → Rep.ty = etcdserverpb.LeaseKeepAliveResponse.ty →
  go.typeSetContains srv.ty etcdserverpb.LeaseServer.ty = true →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      (□ ∀ l : Loc, l ↦ (zero_val etcdserverpb.LeaseKeepAliveRequest) -∗ Req.own l) ∗
      grpcStreamHandlerOk #(methods srv.ty go!"LeaseKeepAlive" srv.v) S Up Spec ∗
      grpcStreamSpecAt Spec ci γ Dn ∗ S ∗
      srvRawStreamIsW st γ Req Rep Up Dn ci cd ∗ srvRecvTok (Req := Req) γ [] ∗
      srvSendTok (Rep := Rep) γ [] ∗ streamAuxTok γ }}
    (streamHandlerCall (@! etcdserverpb._Lease_LeaseKeepAlive_Handler) #(GoInterface.ok srv) #st)
  {{ (err : GoInterface), RET #err; go_etcd_io.etcd.cache.v3.srvErrOk err ∗ S }}

end spec

end EtcdGrove
end Perennial
