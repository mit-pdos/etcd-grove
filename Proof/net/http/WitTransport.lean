/-
**The witnesses of the HTTP client's producers of errors** (etcd-grove#94 pinH H1v, 2026-12-16; consistency-only,
`Interp.lean`): `transport.NewTimeoutTransport.implOk`, `http.ClientGet_implOk` and `leasehttp.ClientDo.implOk`, each
stated at the interpreted record `httpPredsInterp` (`InterpAll.lean`) with its `X.impl` (and the transport's
`Transport.RoundTrip.impl`) replaced by a closed model body. In the reading no dial succeeds: every request fails
with the dial's error, the model error `deErr` (`InterpErr.lean`: `context.DeadlineExceeded`'s value, what a dial
that times out amounts to), whose `Error()` returns (`errStrOk_deErr`) and which is a `netErr`/`transportErr` of the
reading (`modelErr_deErr`). Untrusted; the models are never run.

Go behaviours (go1.27.3, etcd `client/pkg/v3/transport`):
* `NewTimeoutTransport` (`timeout_transport.go`) returns a fresh `*http.Transport` and no error (its `TLSInfo` is
  empty, so `info.ClientConfig()` does not fail, `transport.go:27-31`); the model's pointer is `nil` in place of the
  fresh one (`transport.NewTimeoutTransport.model`: `Transport` is an axiomatized type, which no model allocates);
* that transport's `RoundTrip` returns `(nil, err)` with the dial's error (`transport.go:714-718`, `getConn`; the
  dial's error unwrapped without a proxy, `dialConn`'s `wrapErr`, `transport.go:1871-1877`);
* `Client.Get` and `Client.Do` return `(nil, err)`, `err` the `*url.Error` wrapping the transport's error
  (`client.go:609-751`, `uerr`); the models return the transport's error itself (what the axioms state of the error,
  `errStrOk` and `transportErr`, holds of both).
-/
module

public import Proof.net.http.InterpAll
public import Proof.net.http.Axioms
public import Proof.go_etcd_io.etcd.client.pkg.v3.transport.NewTimeoutTransport
public import Proof.go_etcd_io.etcd.server.v3.lease.leasehttp.ClientDo

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode
open scoped http

section models
variable [GooseExts] [GoGlobalContext]

/-- The model's failed request: `(nil, deErr)`, as a `(*Response, error)` pair. -/
def http.failedRespV : val := PairV #(null : Loc) #http.deErr

/-- `(*Transport).RoundTrip`'s model (receiver, request): the dial fails, `(nil, deErr)`. -/
def http.rtModel : val := LamV "t" (Lam "r" (Val http.failedRespV))

/-- `(*Client).Get`'s and `(*Client).Do`'s model (receiver, URL or request): `(nil, deErr)`. -/
def http.clientFailModel : val := LamV "c" (Lam "x" (Val http.failedRespV))

/-- `transport.NewTimeoutTransport(info, dt, rd, wr)`'s model: a transport pointer and no error. The pointer is
`nil`, not a fresh allocation: `http.Transport` is an axiomatized type of the translation (its `TypedPointsto` is
`sorry -- axiomatized type`, `GeneratedProof/net/http/chunk2.lean`), so a model cannot allocate one without
`sorryAx`; the post claims nothing of the pointer but `transportRtOkP`, which the model's `RoundTrip` (`http.rtModel`,
which ignores its receiver) meets for every receiver. -/
def transport.NewTimeoutTransport.model : val :=
  LamV "info" (Lam "dt" (Lam "rd" (Lam "wr" (Val (PairV #(null : Loc) #GoInterface.nil)))))

end models

section witnesses
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [ctx_sem : _root_.Perennial.context.Assumptions]

/-- The model error is an interpreted `netErr`. -/
theorem http.netErrP_interp_deErr : ⊢ http.netErrP (httpPredsInterp : http.HttpPreds GF) http.deErr := by
  unfold http.netErrP
  dsimp only
  unfold http.netErrRaw.interp
  imodintro
  iapply http.modelErr_deErr

/-- The model error is an interpreted `transportErr`. -/
theorem http.transportErrP_interp_deErr (ctx : GoInterfaceOk) :
    ⊢ http.transportErrP (httpPredsInterp : http.HttpPreds GF) ctx http.deErr := by
  unfold http.transportErrP
  dsimp only
  unfold http.transportErrRaw.interp
  imodintro
  iapply http.modelErr_deErr

theorem http.deErr_ne_nil : http.deErr ≠ GoInterface.nil := by
  simp

/-- `RoundTrip`'s model is a round tripper of every network under the reading: it fails with the model error and
gives the request back. -/
theorem http.transportRtOkP_interp_rtModel (H : http.HttpNet GF) (tr : Loc) :
    ⊢ http.transportRtOkP (httpPredsInterp : http.HttpPreds GF) H http.rtModel tr := by
  unfold http.transportRtOkP http.rtTripleP
  iintro !> %r %R %γk %K %Φ !> ⟨Hown, -⟩ HΦ
  unfold http.rtModel http.failedRespV
  wp_auto
  iapply HΦ
  iframe Hown
  ileft
  isplitr
  · ipureintro; exact http.deErr_ne_nil
  isplitr
  · iapply http.errStrOk_deErr
  · iapply http.netErrP_interp_deErr

/-- **`transport.NewTimeoutTransport.implOk` under the shared reading**, of the models
`transport.NewTimeoutTransport.model` (a fresh `Transport`, no error) and `http.rtModel` (`RoundTrip` fails with
the dial's error). -/
theorem transport.NewTimeoutTransport.implOk_witness
    [_root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.Assumptions]
    [_root_.Perennial.net.http.Assumptions] :
    transport.NewTimeoutTransport.implSpecP (GF := GF) (hG := hG)
      transport.NewTimeoutTransport.model http.rtModel (httpPredsInterp : http.HttpPreds GF) := by
  intro info dt rd wr _
  wp_start
  iapply HΦ
  iright
  isplitr
  · ipureintro; rfl
  iintro !> %H
  iapply http.transportRtOkP_interp_rtModel

/-- **`http.ClientGet_implOk` under the shared reading**, of the model `http.clientFailModel`: `Get` fails with the
dial's error. -/
theorem http.ClientGet_implOk_witness [_root_.Perennial.net.http.Assumptions] (H : http.HttpNet GF) :
    http.ClientGet_implSpecP http.clientFailModel (httpPredsInterp : http.HttpPreds GF) H := by
  intro c rt ti tmo cr a path _ _ _ _ _ _
  iintro %Φ !> - HΦ
  unfold http.clientFailModel http.failedRespV
  wp_auto
  iapply HΦ
  ileft
  isplitr
  · ipureintro; exact http.deErr_ne_nil
  iapply http.errStrOk_deErr

/-- **`leasehttp.ClientDo.implOk` under the shared reading**, of the model `http.clientFailModel`: `Do` fails with
the dial's error, a `transportErr` of the reading. -/
theorem leasehttp.ClientDo.implOk_witness [_root_.Perennial.net.http.Assumptions] :
    leasehttp.ClientDo.implSpecP (GF := GF) (hG := hG) http.clientFailModel
      (httpPredsInterp : http.HttpPreds GF) := by
  intro H c rt ti cr r R γk bs ctx cd _ _
  iintro %Φ !> - HΦ
  unfold http.clientFailModel http.failedRespV
  wp_auto
  iapply HΦ
  unfold leasehttp.doRespP
  ileft
  isplitr
  · ipureintro; exact http.deErr_ne_nil
  isplitr
  · iapply http.errStrOk_deErr
  · iapply http.transportErrP_interp_deErr

end witnesses

end EtcdGrove
end Perennial

#print axioms Perennial.EtcdGrove.transport.NewTimeoutTransport.implOk_witness
#print axioms Perennial.EtcdGrove.http.ClientGet_implOk_witness
#print axioms Perennial.EtcdGrove.leasehttp.ClientDo.implOk_witness
