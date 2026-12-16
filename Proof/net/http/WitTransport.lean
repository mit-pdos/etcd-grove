/-
**The witnesses of the HTTP client's producers of errors** (etcd-grove#94 pinH H1v, 2026-12-16; consistency-only,
`Interp.lean`): `transport.NewTimeoutTransport.implOk` and `leasehttp.ClientDo.implOk` (`http.ClientGet_implOk`'s: `WitClientGet.lean`), each
stated at the interpreted record `httpPredsInterp` (`InterpAll.lean`) with its `X.impl` (and the transport's
`Transport.RoundTrip.impl`) replaced by a closed model body. In the reading no dial succeeds: every request fails
with the dial's error, the model error `deErr` (`InterpErr.lean`: `context.DeadlineExceeded`'s value, what a dial
that times out amounts to), whose `Error()` returns (`errStrOk_deErr`) and which is a `netErr`/`transportErr` of the
reading (`modelErr_deErr`). Untrusted; the models are never run.

Go behaviours (go1.27.3, etcd `client/pkg/v3/transport`):
* `NewTimeoutTransport` (`timeout_transport.go`) returns a fresh `*http.Transport` and no error (its `TLSInfo` is
  empty, `tlsEmpty`, so `info.ClientConfig()` does not fail, `transport.go:27-31`, `listener.go:562-573`); the model's pointer is `nil` in place of the
  fresh one (`transport.NewTimeoutTransport.model`: `Transport` is an axiomatized type, which no model allocates);
* that transport's `RoundTrip` returns `(nil, err)` with the dial's error (`transport.go:714-718`, `getConn`; the
  dial's error unwrapped without a proxy, `dialConn`'s `wrapErr`, `transport.go:1871-1877`);
* `Client.Do` returns `(nil, err)`, `err` the `*url.Error` wrapping the transport's error
  (`client.go:609-751`, `uerr`); the models return the transport's error itself (what the axioms state of the error,
  `errStrOk` and `transportErr`, holds of both).
-/
module

public import Proof.net.http.WitClientGet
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

/-- `(*Transport).RoundTrip`'s model (receiver, request): the dial fails, `(nil, deErr)`. -/
def http.rtModel : val := LamV "t" (Lam "r" (Val http.failedRespV))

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
  isplitr
  · iintro !> %H
    iapply http.transportRtOkP_interp_rtModel
  · dsimp only [http.transportOkP, http.transportOkRaw.interp]
    iintro !>
    itrivial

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
