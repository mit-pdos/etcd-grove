/-
`leasehttp.TimeToLiveHTTP(ctx, id, keys, url, rt)` (`server/lease/leasehttp/http.go`), with its body:
`EtcdServer.leaseTimeToLive`'s forward of a member's time-to-live request to the leader. T5(b) of
`notes/ttlhttp-plan.md` (coordinator-E #89 7441115605; ledger 2026-12-05 "T5(b): `TimeToLiveHTTP.spec`").
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SrvCtxWeak
public import Proof.net.http.NetCtx
public import Proof.go_etcd_io.etcd.server.v3.lease.leasehttp.Defs
public import Proof.go_etcd_io.etcd.server.v3.lease.leasehttp.RenewErr
public import Proof.go_etcd_io.etcd.server.v3.lease.leasepb.PbLeaseInternalResponse
public import Proof.go_etcd_io.etcd.client.pkg.v3.transport.Defs
public import GeneratedProof.go_etcd_io.etcd.server.v3.lease.leasehttp

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.lease.leasehttp

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.leasehttp.Assumptions]

/-- **`TimeToLiveHTTP(ctx, id, keys, url, rt)`**: asks the member at `url`'s host for lease `id`'s
time to live. The result is one of:
- `nil`, with the decoded reply: an owned `*LeaseInternalResponse` holding `c`, its sub-messages owned too, whose
  `LeaseTimeToLiveResponse` and its `Header` are set, of lease `id`, unknown fields valid, its encoding a byte slice's
  (below `2 ^ 63`);
- `nil` and the lessor's `ErrLeaseNotFound` (the member's `404`; `applyErrIs`);
- `nil` and an error `errors.Is` does not find to be `ErrLeaseNotFound` (`notLeaseNotFound`).

**The host's protocol.** `url` is the literal `"http://" ++ host ++ "/leases/internal"`, as `leaseTimeToLive` builds it
from a member's peer URL (`url + leasehttp.LeaseInternalPrefix`), and the host's protocol `P` (`httpProtoAt`) streams no request to the lease paths
(`leaseNoStream`). A `200` at this path is decodable (`ttlProtoOk`); `raftProto` meets both
(`raftProto_leaseNoStream`, `raftProto_ttlProtoOk`). A reply and `ErrLeaseNotFound` come with the fact that the host
answered so (`ttlAnswered`).

**The request.** The round tripper is the peers' (`transport.peerRtOk`: a `*http.Transport`, a round tripper
of every network). The context is `ClientDo`'s, `doReq`'s facts (`ctxDoneErr`, `netCtxOk`,
`ctxCauseOk`).

**Go** (`http.go`):
- `proto.Marshal` of the request;
- `http.NewRequest(POST, url, bytes.NewReader(...))`, `Content-Type` set, `WithContext(ctx)`;
- `Do` on a client whose `CheckRedirect` returns `ErrUseLastResponse`;
- `readResponse`;
- `408` → `ErrLeaseHTTPTimeout`, `404` → `ErrLeaseNotFound`, another non-`200` → `fmt.Errorf("lease:
  unknown error(%s)")`;
- `proto.Unmarshal`, whose error (`%w`) a decodable `200` excludes;
- the `ID` check, `fmt.Errorf("lease: TTL id mismatch")`.

**Divergence from SpecPlan.** The post has no `ltlView`, the handler's view of the member: nothing yet
gives a source for it (ledger). -/
abbrev leasehttp.TimeToLiveHTTP.spec : Prop :=
  ∀ (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (id : w64) (keys : Bool)
    (url host : GoString) (rt : GoInterface) (P : http.Proto GF),
  url = go!"http://" ++ host ++ leaseInternalPath → http.urlHostOk host →
  leasehttp.leaseNoStream P → leasehttp.ttlProtoOk P →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease.leasehttp ∗
      v3rpc.ctxDoneErr ctx cd ∗ http.netCtxOk ctx ∗ v3rpc.ctxCauseOk ctx ∗
      transport.peerRtOk rt ∗ http.httpProtoAt host P }}
    (App (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.lease.leasehttp.TimeToLiveHTTP))
      (Val #(GoInterface.ok ctx))) (Val #id)) (Val #keys)) (Val #url)) (Val #rt))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
      (⌜err = GoInterface.nil⌝ ∗ ∃ c : EtcdPb.LeaseIntRespC, EtcdPb.leaseIntRespDecC resp c ∗
          ⌜EtcdPb.leaseIntRespUfValid c ∧ EtcdPb.leaseIntRespSize c < 2 ^ 63 ∧
            ∃ t h, c.ttlResp = some t ∧ t.header = some h ∧ t.id = id⌝ ∗ leasehttp.ttlAnswered P) ∨
      (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ applyErrIs err ∗ leasehttp.ttlAnswered P) ∨
      (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ leasehttp.notLeaseNotFound err) }}

end spec

end EtcdGrove
end Perennial
