/-
`(*etcdserverpb.kVClient).RangeStream(ctx, in, opts...)` (`api/etcdserverpb/rpc_grpc.pb.go`, the
generated server-streaming stub of the streamed range; #101 item 7). Lean-first (no Rocq counterpart);
the vocabulary is `Proof/google_golang_org/grpc/InvGrpcStream.lean` and
`server/v3/etcdserver/api/v3rpc/PerTypeRangeStream.lean` (the range stream's messages).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.PerTypeRangeStream
public import Proof.go_etcd_io.etcd.client.v3.InvKVConn
public import Proof.google_golang_org.grpc.InvGrpcStreamer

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

/-- `c.RangeStream(ctx, in, opts...)` on a stub on a connection to the servers at `addrs`
(`kvStubAt`, `etcdWatchConn`), for the stream specification and the client's content each server
registered for the method (`isGrpcStreamsMd`, as `watchClient.Watch.spec`'s), with call options all
grpc's scalar options (`scalarOpts`: the interceptor's `max = 0` path, which takes a server-streaming
descriptor; `notes/specs-only/ledger.md`, 2026-12-21) and a request `in` (`pbRangeRequestS.send`,
the client's content `Up 0 m`): `NewStream` of `"/etcdserverpb.KV/RangeStream"` with
`grpc.StaticMethod()` before the options and the service's first `StreamDesc`
(`kvRangeStreamDescOk`: server-streaming), wrapped in a `GenericClientStream[RangeRequest,
RangeStreamResponse]`, then `SendMsg(in)` and `CloseSend()` (I-N): the client end of a fresh stream
(`cliBidiStreamIs`, as the watch's) whose one request `m` was sent and the up queue closed after it
(`upLb γ [m]`, `upClosed γ [m]`; the sender's token is `CloseSend`'s), the receiver's token at `[]`, the stream specification at
every dispatch of an attempt; or a `nil` stream and a client error (`cliOpenErr`: the opening's, or
the send's or the close's, whose stream is dropped). The request is given back either way. -/
abbrev kVClient.RangeStream.spec : Prop :=
  ∀ (kc conn : Loc) (addrs : List GoString) (ics : List GoFunc)
    (Up : Nat → (v3rpc.pbRangeRequestS (GF := GF)).M → IProp GF)
    (Spec : GoString → GrpcMd → StreamSpec (GF := GF) v3rpc.pbRangeStreamResponse) (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (om : GrpcMd) (inp : Loc) (m : (v3rpc.pbRangeRequestS (GF := GF)).M) (opts : GoSlice)
    (vs : List GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ levelTok 0 ∗
      (kvStubAt kc conn ∗ etcdWatchConn conn addrs ics ∗
      isGrpcStreamsMd (Req := v3rpc.pbRangeRequestS) (Rep := v3rpc.pbRangeStreamResponse) addrs
        go!"/etcdserverpb.KV/RangeStream" (fun _ => Up) Spec ∗
      v3rpc.kvRangeStreamDescOk ∗ ctxOk ctx cd ∗ metadata.outMD ctx om ∗ opts ↦*□ vs ∗ callOptsOk vs ∗
      ⌜scalarOpts vs⌝ ∗ (v3rpc.pbRangeRequestS (GF := GF)).send inp m ∗ Up 0 m ∗
      ⌜(v3rpc.pbRangeRequestS (GF := GF)).wireLen m < grpcMsgMax⌝) }}
    (App (App (App (Val (kc @!! go.GoType.PointerType etcdserverpb.kVClient.ty @!! go!"RangeStream"))
      (Val #(GoInterface.ok ctx))) (Val #inp)) (Val #opts))
  {{ (cs err : GoInterface), RET (PairV #cs #err); levelTok 0 ∗
      (v3rpc.pbRangeRequestS (GF := GF)).send inp m ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ (γ : StreamNames)
          (Dn : GoString → GrpcMd → Nat → (v3rpc.pbRangeStreamResponse (GF := GF)).M → IProp GF)
          (cd' : context.ContextDesc (IProp GF)),
        cliBidiStreamIs cs γ v3rpc.pbRangeRequestS v3rpc.pbRangeStreamResponse Up
          (fun a md => iprop(⌜a ∈ addrs⌝ ∗ clientAttemptMd conn om md)) Dn cd' clientRes ∗
        upLb (Req := v3rpc.pbRangeRequestS) γ [m] ∗ upClosed (Req := v3rpc.pbRangeRequestS) γ [m] ∗
        cliRecvTok (Rep := v3rpc.pbRangeStreamResponse) γ [] ∗
        □ (∀ a md, ⌜a ∈ addrs⌝ -∗ clientAttemptMd conn om md -∗ Spec a md γ (Dn a md))) ∨
      (⌜cs = GoInterface.nil⌝ ∗ cliOpenErr err)) }}

end spec

end EtcdGrove
end Perennial
