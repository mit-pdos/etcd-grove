/-
The trust boundary: `transport.NewTimeoutTransport` (`go.etcd.io/etcd/client/pkg/v3/transport` is
names-only; the HTTP boundary's, D39). Why it is true of the Go code: its spec's docstring.

(etcd-grove#94 batch S, 2026-12-16) The table entry is pinned by the package's `Assumptions` to an `opaque`
body (`TrustedCode/`, goose `trusted`): the axiom is `transport.NewTimeoutTransport.implOk`, of that body, and
`transport.NewTimeoutTransport.wp_proof` is a theorem from it. The post's round tripper is an `*http.Transport`, whose
`RoundTrip` it claims (`http.roundTripperOk`): net/http's `Assumptions`, which the axiom takes, pin
`methods (ptr Transport) "RoundTrip"` to the `opaque` `Transport.RoundTrip.impl`. No witness: the post claims that
opaque body is a round tripper of every network (a shared model of `reqOwn`, `reqStream`, `respAt`, `respReader`,
`respCloser`, `errStrOk`/`netErr` of net/http's errors needed, `notes/axiom-review/pinS-http.md`).
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.NewTimeoutTransport
public import Proof.net.http.Preds
public import Proof.go_etcd_io.etcd.client.pkg.v3.transport.DefsP

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.client.pkg.v3
open scoped http

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

include sem in
/-- **Trust boundary**: `transport.NewTimeoutTransport.spec` of the `opaque` body
`go_etcd_io.etcd.client.pkg.v3.transport.NewTimeoutTransport.impl` (`TrustedCode/`, goose `trusted`; etcd-grove#94
batch S, 2026-12-16), to which the package's `Assumptions` pin the table entry, with net/http's `Assumptions` pinning
the returned `*Transport`'s `RoundTrip` to `Transport.RoundTrip.impl`. Until then the axiom
`transport.NewTimeoutTransport.wp_proof` over the entry itself, which an instance could bind to another body. Why it is
true of the Go code: the spec's docstring.
(etcd-grove#94 pinH H0, 2026-12-16) Stated over the literal record of the sealed predicates (`http.httpPredsLit` and the body `Transport.RoundTrip.impl`), so that
the statement names each opaque it speaks of (pin gate G-6); the old statement is the theorem `transport.NewTimeoutTransport.implOk_lit`.

(p2-mainlibs, 2026-12-28, coordinator-E #102 8139051641: `implSpecPN`, until then `implSpecP`, which is
`transport.NewTimeoutTransport.implOk_P`) The first conjunct: at a `TLSInfo` with no certificate, key or CA file, no local
address and `EmptyCN` false (`transport.tlsNone`) the error is `nil`.
Go example (`examples/premisefix/transportnoerr`, `TestNoErrorAtTlsNone` and `TestErrorsOutsideTlsNone`; measured:
passes at the etcd pin with go1.27.3): `NewTimeoutTransport` (`client/pkg/transport/timeout_transport.go:27`) returns an
error only when `NewTransport` does (`transport.go:27-31`), and `NewTransport` at three sites only, none reached under the
premise: `ClientConfig`'s CA pool (`listener.go:576-581`, `tlsutil.NewCertPool(info.cafiles())`, run only when `cafiles()`
is non-empty, i.e. `TrustedCAFile` is set, `listener.go:520-526`), `ClientConfig`'s `EmptyCN` check (`listener.go:588-610`,
run only when `EmptyCN` is set; `baseConfig`, `listener.go:566-570`, runs only when a certificate or key file is set), and
`net.ResolveTCPAddr` of the local address (`transport.go:34-38`, run only when `LocalAddr` is set). The rest of
`NewTransport` and `NewTimeoutTransport` builds the transports and returns `nil`. Outcome excluded: an error at the zero
`TLSInfo` or at the member's peer `TLSInfo` (zero but `AllowedCNs`, `AllowedHostnames`, `MinVersion`, `MaxVersion`); the
test's second function shows each of the three sites does fail once its field is set. -/
axiom transport.NewTimeoutTransport.implOk [_root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.Assumptions]
    [_root_.Perennial.net.http.Assumptions] :
    transport.NewTimeoutTransport.implSpecPN (GF := GF) (hG := hG)
      _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.NewTimeoutTransport.impl
      _root_.Perennial.net.http.Transport.RoundTrip.impl (httpPredsLit : http.HttpPreds GF)

include sem in
/-- `transport.NewTimeoutTransport.implOk` without its first conjunct: its statement until 2026-12-28. -/
theorem transport.NewTimeoutTransport.implOk_P [_root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.Assumptions]
    [_root_.Perennial.net.http.Assumptions] :
    transport.NewTimeoutTransport.implSpecP (GF := GF) (hG := hG)
      _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.NewTimeoutTransport.impl
      _root_.Perennial.net.http.Transport.RoundTrip.impl (httpPredsLit : http.HttpPreds GF) :=
  transport.NewTimeoutTransport.implSpecP_of_PN transport.NewTimeoutTransport.implOk

end proof

section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.Assumptions]
variable [http_sem : _root_.Perennial.net.http.Assumptions]

open Iris.ProofMode in
/-- `transport.NewTimeoutTransport.implOk`'s old statement, `implSpec` of the body (etcd-grove#94 pinH H0): the
predicates by `rfl`, the round tripper by `http.roundTripperOk_of_transportRtOk`. -/
theorem transport.NewTimeoutTransport.implOk_lit :
    transport.NewTimeoutTransport.implSpec (GF := GF) (hG := hG)
      _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.NewTimeoutTransport.impl := by
  intro info dt rd wr hinfo
  wp_start
  wp_apply (transport.NewTimeoutTransport.implOk_P info dt rd wr hinfo) as %tr %err Hpost
  iapply HΦ
  icases Hpost with (%h | ⟨%h, #Ht, #Htok⟩)
  · ileft; ipureintro; exact h
  · iright
    isplitr
    · ipureintro; exact h
    imodintro
    iintro %H
    iapply http.roundTripperOk_of_transportRtOk
    isplitr
    · iapply Ht
    · rw [← http.transportOkP_lit]
      iexact Htok

/-- `transport.NewTimeoutTransport.spec` from the axiom on the body the `Assumptions` pin the entry to. -/
theorem transport.NewTimeoutTransport.wp_proof :
    transport.NewTimeoutTransport.spec (GF := GF) (hG := hG) := by
  unfold transport.NewTimeoutTransport.spec
  simp only [func_unfold]
  exact transport.NewTimeoutTransport.implOk_lit

open Iris.ProofMode in
/-- **`transport.NewTimeoutTransport.specReadable`**: at `transport.tlsNone` the call returns no error (the axiom's first
conjunct), and the round tripper as in `implOk_lit`. -/
theorem transport.NewTimeoutTransport.wp_proofReadable :
    transport.NewTimeoutTransport.specReadable (GF := GF) (hG := hG) := by
  unfold transport.NewTimeoutTransport.specReadable transport.NewTimeoutTransport.specErrT
  simp only [func_unfold]
  intro info dt rd wr hinfo hnone
  wp_start
  wp_apply (transport.NewTimeoutTransport.implOk info dt rd wr hinfo) as %tr %err ⟨%hnil, Hpost⟩
  iapply HΦ
  icases Hpost with (%h | ⟨%h, #Ht, #Htok⟩)
  · exact absurd (hnil hnone) h
  · iright
    isplitr
    · ipureintro; exact h
    imodintro
    iintro %H
    iapply http.roundTripperOk_of_transportRtOk
    isplitr
    · iapply Ht
    · rw [← http.transportOkP_lit]
      iexact Htok

end link

end EtcdGrove
end Perennial
