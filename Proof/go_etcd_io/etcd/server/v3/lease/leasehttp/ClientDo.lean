/-
`leasehttp.ClientDo.spec`, assumed: a trust-boundary contract of Go's `net/http` client (T1 (A) of
`notes/ttlhttp-plan.md`; its statement file's docstring says why it holds). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.leasehttp.ClientDo
public import Proof.net.http.Preds

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open scoped http

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `leasehttp.ClientDo.spec` of the body `impl` in place of `(*Client).Do`'s entry (etcd-grove#94 N2). -/
abbrev leasehttp.ClientDo.implSpec (impl : val) : Prop :=
  ∀ (H : http.HttpNet GF) (c : Loc) (rt : GoInterface) (ti : GoInterfaceOk) (cr : GoFunc)
      (r : Loc) (R : http.HReq) (γk : GName) (bs : List w8) (ctx : GoInterfaceOk)
      (cd : context.ContextDesc (IProp GF)),
    rt = GoInterface.ok ti → ti.ty = go.GoType.PointerType _root_.Perennial.net.http.Transport.ty →
    ⊢ {{ isPkgInit (PROP := IProp GF) pkg_id.net.http ∗ http.clientAt c rt (W64 0) cr ∗
          http.redirLastOk cr ∗ http.roundTripperOk H rt ∗ leasehttp.doReq r R (.fixed bs) ctx cd ∗
          http.reqSendOk H R γk (.fixed bs) ∗ http.reqTicket γk ∗
          http.httpProtoAt R.host (H.proto R.host) ∗ □ (H.proto R.host).req R γk }}
        (App (App (Val impl) (Val #c)) (Val #r))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
          leasehttp.doResp H R γk ctx resp err }}

/-- `leasehttp.doReq` over the predicates `Q` (`http.HttpPreds`, etcd-grove#94 pinH H0). -/
def leasehttp.doReqP (Q : http.HttpPreds GF) (r : Loc) (R : http.HReq) (K : http.Body) (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) : IProp GF :=
  iprop(http.reqOwnP Q r R ∗ http.reqStreamP Q r K ∗ http.reqCtxP Q r ctx ∗
    v3rpc.ctxDoneErr ctx cd ∗ http.netCtxOk ctx ∗ v3rpc.ctxCauseOk ctx)

/-- `leasehttp.doResp` over the predicates `Q` (etcd-grove#94 pinH H0). -/
def leasehttp.doRespP (Q : http.HttpPreds GF) (H : http.HttpNet GF) (R : http.HReq) (γk : GName) (ctx : GoInterfaceOk)
    (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop(⌜err ≠ GoInterface.nil⌝ ∗ http.errStrOk err ∗ http.transportErrP Q ctx err ∨
    ⌜err = GoInterface.nil⌝ ∗ ∃ (st : w64) (rd : GoInterface),
      http.respAt resp st rd (fun hc => ∃ hs, (H.proto R.host).rhdr R hs ∧ http.srvView hs hc) ∗
      (□ ∃ w, (H.proto R.host).resp R γk st w) ∗
      http.respReaderP Q H rd R γk st [] ∗ http.respCloserP Q rd ∗
      □ (∀ e, http.readErrOfP Q rd e -∗ http.transportErrP Q ctx e))

/-- `leasehttp.ClientDo.implSpec` over the predicates `Q` (etcd-grove#94 pinH H0). -/
abbrev leasehttp.ClientDo.implSpecP (impl : val) (Q : http.HttpPreds GF) : Prop :=
  ∀ (H : http.HttpNet GF) (c : Loc) (rt : GoInterface) (ti : GoInterfaceOk) (cr : GoFunc)
      (r : Loc) (R : http.HReq) (γk : GName) (bs : List w8) (ctx : GoInterfaceOk)
      (cd : context.ContextDesc (IProp GF)),
    rt = GoInterface.ok ti → ti.ty = go.GoType.PointerType _root_.Perennial.net.http.Transport.ty →
    ⊢ {{ isPkgInit (PROP := IProp GF) pkg_id.net.http ∗ http.clientAt c rt (W64 0) cr ∗
          http.redirLastOk cr ∗ http.roundTripperOkP Q H rt ∗ leasehttp.doReqP Q r R (.fixed bs) ctx cd ∗
          http.reqSendOk H R γk (.fixed bs) ∗ http.reqTicket γk ∗
          http.httpProtoAtP Q R.host (H.proto R.host) ∗ □ (H.proto R.host).req R γk }}
        (App (App (Val impl) (Val #c)) (Val #r))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
          leasehttp.doRespP Q H R γk ctx resp err }}

/-- `Client.Do` of `leasehttp`'s client (trust boundary; review `notes/axiom-review/leasehttp-clientdo.md`).
**The post is a direct claim about the real `(*http.Transport).RoundTrip`**; it does not follow from the premise `roundTripperOk`,
whose triple asks the context `reqCtxBg`: the request's context is the caller's `ctx`, of which `doReq` says other facts
(`ctxDoneErr`, `netCtxOk`, `ctxCauseOk`). The premise is kept because its `transportOk` part, with `ti.ty`, says which transport it is.
**Do not reuse these premises for a client that follows redirects** (`redirLastOk` excludes them, so the call sends one request): a followed
`Location` gives the round tripper a new request, whose URL can have a user and a fragment and whose host's protocol nobody
gave (`examples/premisefix/httphost/redirect_test.go`, `notes/axiom-review/leasehttp-clientdo.md`).
(etcd-grove#94 pinH H0, 2026-12-16) Stated over the literal record of the sealed predicates (`http.httpPredsLit`), so that
the statement names each opaque it speaks of (pin gate G-6); the old statement is the theorem `leasehttp.ClientDo.implOk_lit`. -/
axiom leasehttp.ClientDo.implOk [_root_.Perennial.net.http.Assumptions] : leasehttp.ClientDo.implSpecP (GF := GF) (hG := hG)
  _root_.Perennial.net.http.Client.Do.impl (httpPredsLit : http.HttpPreds GF)

/-- `leasehttp.ClientDo.implOk`'s old statement, `implSpec` of the body (`rfl` of the predicates). -/
theorem leasehttp.ClientDo.implOk_lit [_root_.Perennial.net.http.Assumptions] :
    leasehttp.ClientDo.implSpec (GF := GF) (hG := hG) _root_.Perennial.net.http.Client.Do.impl :=
  leasehttp.ClientDo.implOk

/-- `leasehttp.ClientDo.spec` from `leasehttp.ClientDo.implOk`, on the body net/http's `Assumptions` pin
`(*Client).Do` to (etcd-grove#94 N2, 2026-12-15; until then this was the axiom, naming the method table's
entry). -/
theorem leasehttp.ClientDo.wp_proof [package_sem : _root_.Perennial.net.http.Assumptions] :
    leasehttp.ClientDo.spec (GF := GF) (hG := hG) := by
  intro H c rt ti cr r R γk bs ctx cd h1 h2
  wp_start as Hpre
  wp_apply (leasehttp.ClientDo.implOk_lit H c rt ti cr r R γk bs ctx cd h1 h2) $$ [$Hpre]
  iexact HΦ

end proof

end EtcdGrove
end Perennial
