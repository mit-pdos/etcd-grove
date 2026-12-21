/-
`etcdserver.HashByRev(ctx, cid, cc, url, rev)` (`server/etcdserver/corrupt.go:579-625`, fork pin `a495219401b0`): the
corruption checker's peer request for a member's hash at `rev`, over HTTP. Lean-first (no Rocq counterpart);
#99, helper "http", 2026-12-19 (Phase A, spec-first).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.HashKVPeerDefs
public import Proof.go_etcd_io.etcd.client.pkg.v3.transport.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SrvCtxWeak
public import Proof.net.http.NetCtx

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`HashByRev(ctx, cid, cc, url, rev)`**: asks the member at `url` for its hash at `rev`. Either `nil` and a
fresh response with its `Header` set whose answer meets the host's answer contract at `rev` (`hkvRespRcvd Hk
rev`), or no response and a non-nil error the checker can log and walk (`hkvErrOk`: `Error()` returns, and `errors.Is`
against pointer and `rpctypes.EtcdError` targets runs).

**The host.** `url` is a plain peer URL `http://host` (as `getPeerHashKVs` passes a member's `PeerURLs`), `host`
of the grammar `NewRequest` parses (`urlHostOk`), whose protocol `P` (`httpProtoAt`) takes the request and carries
the answer contract `Hk` at `/members/hashkv` (`hkvClientOk`: the `200`'s body is `hkvJson x` with `□ Hk rq x`,
`rq` what the handler decodes of the request's body). The body sent is `hkvReqJson rev`, which the handler decodes
back to `rev` (a lemma of the proof), so the contract is at `rev`.

**The client and the context.** `cc` is `getPeerHashKVs`'s `&http.Client{Transport: s.peerRt, CheckRedirect:
… ErrUseLastResponse}` (`clientAt cc rt 0 cr`, `redirLastOk cr`, `transport.peerRtOk rt`); the context is
`context.WithTimeout(context.Background(), …)`'s, with `leasehttp.ClientDo`'s context facts (`ctxDoneErr`,
`netCtxOk`, `ctxCauseOk`; not `isContext`, which `v3rpc.wp_WithTimeout_weak`'s child, the one with `ctxCauseOk`,
does not give: ledger, 2026-12-19, "`HashByRev.spec` without `isContext`"). `req.Cancel = ctx.Done()` installs the context's `Done` channel in the
`WithContext` copy (`http.WithContext_implSpecP`'s `cancelFromDone`).

**Go**: `json.Marshal` of the request (no error: jsongen's encoder), `http.NewRequest(GET, url + "/members/hashkv",
…)`, `WithContext`, `Content-Type` and `X-Etcd-Cluster-ID` set, `cc.Do`, `io.ReadAll` of the body (deferred
`Close`); a `400` naming `ErrCompacted` or `ErrFutureRev` and a `412` naming `ErrClusterIDMismatch` are those
`rpctypes` errors, another non-`200` a `fmt.Errorf("unknown error: %s", b)`; a `200` is `json.Unmarshal`ed into a
fresh `HashKVResponse`, which on `hkvJson x` succeeds, `Header` set. -/
abbrev HashByRev.spec : Prop :=
  ∀ (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (cid : w64) (cc : Loc) (rt : GoInterface)
    (cr : GoFunc) (url host : GoString) (rev : w64) (P : http.Proto GF) (Hk : HkvAns GF),
  url = go!"http://" ++ host → http.urlHostOk host → hkvClientOk P Hk →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      v3rpc.ctxDoneErr ctx cd ∗ http.netCtxOk ctx ∗ v3rpc.ctxCauseOk ctx ∗
      http.clientAt cc rt (W64 0) cr ∗ http.redirLastOk cr ∗ transport.peerRtOk rt ∗
      http.httpProtoAt host P }}
    (App (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.HashByRev))
      (Val #(GoInterface.ok ctx))) (Val #cid)) (Val #cc)) (Val #url)) (Val #rev))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
      (⌜err = GoInterface.nil⌝ ∗ hkvRespRcvd Hk rev resp) ∨
       (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ hkvErrOk err) }}

end spec

end EtcdGrove
end Perennial
