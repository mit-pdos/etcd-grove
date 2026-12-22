/-
`etcdserverpb._KV_RangeStream_Handler(srv, stream)` (`api/etcdserverpb/rpc_grpc.pb.go`, the generated
server-side handler of the KV service's server-streaming `RangeStream`: `m := new(RangeRequest); if err :=
stream.RecvMsg(m); err != nil { return err }; return srv.(KVServer).RangeStream(m,
&grpc.GenericServerStream[RangeRequest, RangeStreamResponse]{ServerStream: stream})`; #101 item 7).
Lean-first (no Rocq counterpart); as `_Watch_Watch_Handler`, with the method's contract
`grpcSsMethodOk` (`InvSsHandler.lean`).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.InvSsHandler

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

/-- **`_KV_RangeStream_Handler(srv, stream)`** for a service value `srv` whose type implements
`KVServer` (a method-set fact) and whose `RangeStream` meets `Spec` with the client's content `Up` and
the resource `S` (`grpcSsMethodOk`: called with the request received and the wrapped server end), for
messages whose types are `*RangeRequest`/`*RangeStreamResponse` (a fresh `new(RangeRequest)` is a
message the receiver owns), on a raw server end `stream` of a fresh stream with a weak context
(`srvRawStreamIsW`; both tokens at `[]`, its auxiliary name unset: `streamAuxTok`) with the
specification at the run's incoming metadata, `grpcStreamSpecAt Spec ci γ Dn`, and `S`: receives the
request (`RecvMsg`; its error, `io.EOF` or a status error, is returned), wraps the stream and runs
`srv.RangeStream` on them; returns the handler's error, one grpc's `status` takes (`srvErrOk`), and `S`. -/
abbrev etcdserverpb._KV_RangeStream_Handler.spec : Prop :=
  ∀ (Req Rep : StreamMsg GF) (Up : Nat → Req.M → IProp GF) (Spec : GrpcMd → StreamSpec Rep)
    (srv : GoInterfaceOk) (S : IProp GF) (γ : StreamNames) (Dn : Nat → Rep.M → IProp GF)
    (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (st : GoInterface),
  Req.ty = etcdserverpb.RangeRequest.ty → Rep.ty = etcdserverpb.RangeStreamResponse.ty →
  go.typeSetContains srv.ty etcdserverpb.KVServer.ty = true →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      (□ ∀ l : Loc, l ↦ (zero_val etcdserverpb.RangeRequest) -∗ Req.own l) ∗
      grpcSsMethodOk #(methods srv.ty go!"RangeStream" srv.v) S Up Spec ∗
      grpcStreamSpecAt Spec ci γ Dn ∗ S ∗
      srvRawStreamIsW st γ Req Rep Up Dn ci cd ∗ srvRecvTok (Req := Req) γ [] ∗
      srvSendTok (Rep := Rep) γ [] ∗ streamAuxTok γ }}
    (streamHandlerCall (@! etcdserverpb._KV_RangeStream_Handler) #(GoInterface.ok srv) #st)
  {{ (err : GoInterface), RET #err; go_etcd_io.etcd.cache.v3.srvErrOk err ∗ S }}

end spec

end EtcdGrove
end Perennial
