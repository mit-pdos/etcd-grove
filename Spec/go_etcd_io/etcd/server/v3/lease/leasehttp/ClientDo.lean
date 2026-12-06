/-
**`(*http.Client).Do` as `leasehttp`'s two senders call it** (T1 (A) of `notes/ttlhttp-plan.md`, 2026-12-05;
shape OK'd by coordinator-E, #89 7439197748, 7439224248): a trust-boundary contract of Go's `net/http`
client, scoped to the client and the contexts of `leasehttp.TimeToLiveHTTP` and `RenewHTTP`. Lean-first.
Its home is `leasehttp`, not `Proof/net/http`: the context facts (`v3rpc.ctxDoneErr`, `ctxCauseOk`) are
etcd's vocabulary. Its errors are stated in net/http's (`http.transportErr`, coordinator-E #89 7439866161);
leasehttp derives what it needs of them (`leasehttp.transportErr_notLeaseNotFound`). `roundTripperOk`
stays at `reqCtxBg`; only this contract speaks of these contexts.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SrvCtxWeak
public import Proof.net.http.NetCtx
public import Proof.net.http.Boundary
public import Code.net.http
public import Proof.go_etcd_io.etcd.server.v3.lease.leasehttp.RenewErr

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- The request `leasehttp`'s senders hand to `Do`: built by `NewRequest` and `Header.Set`
(`reqOwn r R`, `reqStream r K`), then `WithContext(ctx)` (`reqCtx r ctx`), with `RenewHTTP`'s context facts
(`leasehttp.RenewHTTP.spec`'s docstring, k8s 7f-4 T-f to T-k: `ctxDoneErr`, `netCtxOk`, `ctxCauseOk`). -/
def leasehttp.doReq (r : Loc) (R : http.HReq) (K : http.Body) (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) : IProp GF :=
  iprop(http.reqOwn r R ∗ http.reqStream r K ∗ http.reqCtx r ctx ∗
    v3rpc.ctxDoneErr ctx cd ∗ http.netCtxOk ctx ∗ v3rpc.ctxCauseOk ctx)

/-- `Do`'s answer for a request whose context is `ctx`: an error of net/http's (`errStrOk`, and
`transportErr ctx`: a `*url.Error` wrapping a dial, `RoundTrip` or `Location` error, or the context's
cause), or a response of status `st` whose headers and body are those of the protocol `H.proto R.host`
at `R`, as `roundTripperOk`'s `RoundTrip` gives them (`ClientGet_spec`'s arm): its body reader at `[]`,
the right to close it, and its `Read`s' errors net/http's too (`readErrOf rd e` gives `transportErr ctx
e`: a reset or truncated body, `io.ErrUnexpectedEOF`, the context's cause once it is done mid-body). -/
def leasehttp.doResp (H : http.HttpNet GF) (R : http.HReq) (γk : GName) (ctx : GoInterfaceOk)
    (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop(⌜err ≠ GoInterface.nil⌝ ∗ http.errStrOk err ∗ http.transportErr ctx err ∨
    ⌜err = GoInterface.nil⌝ ∗ ∃ (st : w64) (rd : GoInterface),
      http.respAt resp st rd (fun hc => ∃ hs, (H.proto R.host).rhdr R hs ∧ http.srvView hs hc) ∗
      (□ ∃ w, (H.proto R.host).resp R γk st w) ∗
      http.respReader H rd R γk st [] ∗ http.respCloser rd ∗
      □ (∀ e, http.readErrOf rd e -∗ http.transportErr ctx e))

/-- **`c.Do(r)` of `leasehttp`'s client** (T1 (A); trust boundary): `c` exactly as `TimeToLiveHTTP`
and `RenewHTTP` build it, `&http.Client{Transport: rt, CheckRedirect: func(…) error { return
http.ErrUseLastResponse }}` (`clientAt c rt 0 cr`, `redirLastOk cr`), `rt` a `*http.Transport`, and the
request `doReq`. Go (go1.27.3 `client.go:603-767`, `176-310`): no `Timeout`, so no deadline, timer or
`cancelTimerBody` (`setRequestCancel` returns at once); no `Jar`; `send` checks the request (a `URL`, no
`RequestURI`, a header map: `NewRequest`'s), calls `rt.RoundTrip` once, and wraps an error in a
`*url.Error` (with `Unwrap`); a `3xx` is returned as it is (with no `Location` before `CheckRedirect`,
else `CheckRedirect` answers `ErrUseLastResponse`, compared with `==`; an unparsable `Location` is a
`*url.Error`). Both forms take a fixed body (`.fixed bs`: both senders' `bytes.NewReader`): a streamed
body's reader errors come back as `Do`'s error, and its `Close` runs on the transport's goroutine
(the review, `notes/axiom-review/leasehttp-clientdo.md`, F1, F2). At a protocol (`TimeToLiveHTTP`
and `RenewHTTP` at a peer address; the names-only form, at any HTTP address, was dropped when
`RenewHTTP` moved to the protocol's, coordinator-E #89 7439683810 (b′)): `roundTripperOk H rt`, the
host's protocol `httpProtoAt`, its `req` of `R`, the body's `reqSendOk` and the ticket, as `RoundTrip`
asks; the response is `H`'s at `R`. Beyond `RoundTrip`'s contract, the request's context is `doReq`'s,
not `reqCtxBg`: the transport's `WithCancelCause(req.Context())` and its reads of `httptrace`'s and
`nettrace`'s keys are safe on it (`RenewHTTP.spec`'s docstring), a call cancelled or expired returns a
`*url.Error` of the context's cause (`ctxCauseOk`: a context error or etcd's no-leader error), and every
error, `Do`'s or a body `Read`'s, is net/http's for that context (`transportErr ctx`). -/
abbrev leasehttp.ClientDo.spec : Prop :=
  ∀ (H : http.HttpNet GF) (c : Loc) (rt : GoInterface) (ti : GoInterfaceOk) (cr : GoFunc)
      (r : Loc) (R : http.HReq) (γk : GName) (bs : List w8) (ctx : GoInterfaceOk)
      (cd : context.ContextDesc (IProp GF)),
    rt = GoInterface.ok ti → ti.ty = go.GoType.PointerType _root_.Perennial.net.http.Transport.ty →
    ⊢ {{ isPkgInit (PROP := IProp GF) pkg_id.net.http ∗ http.clientAt c rt (W64 0) cr ∗
          http.redirLastOk cr ∗ http.roundTripperOk H rt ∗ leasehttp.doReq r R (.fixed bs) ctx cd ∗
          http.reqSendOk H R γk (.fixed bs) ∗ http.reqTicket γk ∗
          http.httpProtoAt R.host (H.proto R.host) ∗ □ (H.proto R.host).req R γk }}
        (App (Val (c @!! go.GoType.PointerType _root_.Perennial.net.http.Client.ty @!! go!"Do"))
          (Val #r))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
          leasehttp.doResp H R γk ctx resp err }}

end spec

end EtcdGrove
end Perennial
