/-
`(*etcdserverpb.watchClient).Watch(ctx, opts...)` (`api/etcdserverpb/rpc_grpc.pb.go`, the
generated Watch stub; the watch slice's unit W-W). Lean-first (no Rocq counterpart); the
vocabulary is `Proof/google_golang_org/grpc/InvGrpcStream.lean` and
`server/v3/etcdserver/api/v3rpc/InvWatchStream.lean` (the watch messages, the stub, the
client's end of a watch stream).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvWatchStream
public import Proof.go_etcd_io.etcd.client.v3.InvKVConn
public import Proof.google_golang_org.grpc.InvGrpcStreamer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WatchReqCodec
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WatchStreamU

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

/-- `c.Watch(ctx, opts...)` on a stub on a connection to the servers at `addrs` (`watchStubAt`,
`grpcConn` with no default call options), for the stream specification and the client's content
each server registered for the method (`isGrpcStreams`: per address, D32, 2026-10-22; until then
one address): `NewStream` of `"/etcdserverpb.Watch/Watch"` with `grpc.StaticMethod()` before the
options and the service's first `StreamDesc` (`watchDescOk`), wrapped in a
`GenericClientStream[WatchRequest, WatchResponse]`: the client end of a fresh watch stream at some
address `a` of `addrs` (`cliWatchStreamIs`, both tokens at `[]`, `a`'s content and stream
specification `Spec a md γ Dn`), or a `nil` stream and a client error. Since G2 (2026-10-30), as
`NewStream`'s: the registration is metadata-indexed (`isGrpcStreamsMd`), and the stream was opened
with some metadata `md` an attempt of the call delivers (`clientAttemptMd`), at which the stream
specification is the registration's. Since phase 7's switch (SW1, 2026-11-24, R2, as `NewStream`'s):
one client content `Up` for every address, and neither the address nor the metadata is fixed when
the stream is returned: the stream specification holds at every address of `addrs` and every metadata
an attempt may deliver (`clientAttemptMd`), at that dispatch's content `Dn a md`, and each response
says which dispatch it is (`cliWatchStreamIs`' family, `streamDispIs`). Since phase7-s3-interceptor
(2026-11-26) the error is an opening error (`cliOpenErr`: `cliStreamErr` without `streamErr`, which
etcd's interceptor's own errors, `getToken`'s and its `Unimplemented`, are not known to meet; no
caller used it; `notes/specs-only/ledger.md`). -/
abbrev watchClient.Watch.spec : Prop :=
  ∀ (wc conn : Loc) (addrs : List GoString) (ics : List GoFunc)
    (Up : Nat → v3rpc.WatchReqM → IProp GF)
    (Spec : GoString → GrpcMd → StreamSpec (GF := GF) v3rpc.pbWatchResponseU) (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (om : GrpcMd) (opts : GoSlice) (vs : List GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ levelTok 0 ∗ (v3rpc.watchStubAt wc conn ∗ etcdWatchConn conn addrs ics ∗
      isGrpcStreamsMd (Req := v3rpc.pbWatchRequestU) (Rep := v3rpc.pbWatchResponseU) addrs
        go!"/etcdserverpb.Watch/Watch" (fun _ => Up) Spec ∗
      v3rpc.watchDescOk ∗ ctxOk ctx cd ∗ metadata.outMD ctx om ∗ opts ↦*□ vs ∗ callOptsOk vs) }}
    (App (App (Val (wc @!! go.GoType.PointerType etcdserverpb.watchClient.ty @!! go!"Watch"))
      (Val #(GoInterface.ok ctx))) (Val #opts))
  {{ (cs err : GoInterface), RET (PairV #cs #err); levelTok 0 ∗ ((⌜err = GoInterface.nil⌝ ∗ ∃ (γ : StreamNames)
          (Dn : GoString → GrpcMd → Nat → v3rpc.WatchRespM → IProp GF)
          (cd' : context.ContextDesc (IProp GF)),
        v3rpc.cliWatchStreamIs cs γ Up
          (fun a md => iprop(⌜a ∈ addrs⌝ ∗ clientAttemptMd conn om md)) Dn cd' ∗
        cliSendTok (Req := v3rpc.pbWatchRequestU) γ [] ∗
        cliRecvTok (Rep := v3rpc.pbWatchResponseU) γ [] ∗
        □ (∀ a md, ⌜a ∈ addrs⌝ -∗ clientAttemptMd conn om md -∗ Spec a md γ (Dn a md))) ∨
      -- (phase7-s3-interceptor, 2026-11-26) an opening error, without `streamErr`'s error tree
      (⌜cs = GoInterface.nil⌝ ∗ cliOpenErr err)) }}

end spec

end EtcdGrove
end Perennial
