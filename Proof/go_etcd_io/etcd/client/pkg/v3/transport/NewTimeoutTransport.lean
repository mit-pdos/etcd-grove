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

/-- `transport.NewTimeoutTransport.spec` (`Spec/go_etcd_io/etcd/client/pkg/v3/transport/NewTimeoutTransport.lean`) of a
body `impl` in place of the table entry. -/
abbrev transport.NewTimeoutTransport.implSpec (impl : val) : Prop :=
  ∀ (info : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo) (dt rd wr : w64),
  transport.tlsEmpty info →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport }}
    (App (App (App (App (Val impl) (Val #info)) (Val #dt)) (Val #rd)) (Val #wr))
  {{ (tr : Loc) (err : GoInterface), RET (PairV #tr #err);
      ⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
        □ ∀ H : http.HttpNet GF,
          http.roundTripperOk H (interface.mkOk (go.GoType.PointerType _root_.Perennial.net.http.Transport.ty) #tr) }}

/-- `transport.NewTimeoutTransport.implSpec` over the predicates `Q` (`http.HttpPreds`, etcd-grove#94 pinH H0), with the
returned transport's `RoundTrip` body `rtImpl` applied to it in place of the method table's entry (`http.transportRtOkP`;
`http.roundTripperOk_of_transportRtOk` at `Transport.RoundTrip.impl`, which net/http's `Assumptions` pin the entry to),
and (etcd-grove#94 pinH, 2026-12-16, coordinator-E 7782600396) `http.transportOkP Q tr`: the transport is the one it built
(`timeout_transport.go:27`, `NewTransport`'s `&http.Transport{...}`), which `CloseIdleConnections` takes. -/
abbrev transport.NewTimeoutTransport.implSpecP (impl rtImpl : val) (Q : http.HttpPreds GF) : Prop :=
  ∀ (info : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo) (dt rd wr : w64),
  transport.tlsEmpty info →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport }}
    (App (App (App (App (Val impl) (Val #info)) (Val #dt)) (Val #rd)) (Val #wr))
  {{ (tr : Loc) (err : GoInterface), RET (PairV #tr #err);
      ⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
        (□ ∀ H : http.HttpNet GF, http.transportRtOkP Q H rtImpl tr) ∗ http.transportOkP Q tr }}

include sem in
/-- **Trust boundary**: `transport.NewTimeoutTransport.spec` of the `opaque` body
`go_etcd_io.etcd.client.pkg.v3.transport.NewTimeoutTransport.impl` (`TrustedCode/`, goose `trusted`; etcd-grove#94
batch S, 2026-12-16), to which the package's `Assumptions` pin the table entry, with net/http's `Assumptions` pinning
the returned `*Transport`'s `RoundTrip` to `Transport.RoundTrip.impl`. Until then the axiom
`transport.NewTimeoutTransport.wp_proof` over the entry itself, which an instance could bind to another body. Why it is
true of the Go code: the spec's docstring.
(etcd-grove#94 pinH H0, 2026-12-16) Stated over the literal record of the sealed predicates (`http.httpPredsLit` and the body `Transport.RoundTrip.impl`), so that
the statement names each opaque it speaks of (pin gate G-6); the old statement is the theorem `transport.NewTimeoutTransport.implOk_lit`. -/
axiom transport.NewTimeoutTransport.implOk [_root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.Assumptions]
    [_root_.Perennial.net.http.Assumptions] :
    transport.NewTimeoutTransport.implSpecP (GF := GF) (hG := hG)
      _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.NewTimeoutTransport.impl
      _root_.Perennial.net.http.Transport.RoundTrip.impl (httpPredsLit : http.HttpPreds GF)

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
  wp_apply (transport.NewTimeoutTransport.implOk info dt rd wr hinfo) as %tr %err Hpost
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

end link

end EtcdGrove
end Perennial
