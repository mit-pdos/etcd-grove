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
**(Proposal, not approved, 2026-12-26)** Stated over `implSpecRd`: its error can be read. The statement until then, `implSpecP`, is the
theorem `transport.NewTimeoutTransport.implOkP`.
Assumes that the program does not change `net.DefaultResolver`. With a `Dial` of its own, the program's error can be in the chain
(`net.newDNSError` keeps an error that is a context error), or panic inside the call. No translated program can name the variable (skipped in
`Net/Code/net.toml` and `KvRaft/Code/net.toml`, absent from the main tree). A translation of it must restate this axiom. -/
axiom transport.NewTimeoutTransport.implOk [_root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.Assumptions]
    [_root_.Perennial.net.http.Assumptions] :
    transport.NewTimeoutTransport.implSpecRd (GF := GF) (hG := hG)
      _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.NewTimeoutTransport.impl
      _root_.Perennial.net.http.Transport.RoundTrip.impl (httpPredsLit : http.HttpPreds GF)

/-- `implSpecP` from the axiom: its statement until 2026-12-26. -/
theorem transport.NewTimeoutTransport.implOkP [_root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.Assumptions]
    [_root_.Perennial.net.http.Assumptions] :
    transport.NewTimeoutTransport.implSpecP (GF := GF) (hG := hG)
      _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.NewTimeoutTransport.impl
      _root_.Perennial.net.http.Transport.RoundTrip.impl (httpPredsLit : http.HttpPreds GF) :=
  transport.NewTimeoutTransport.implSpecP_of_rd _ _ _ transport.NewTimeoutTransport.implOk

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
  wp_apply (transport.NewTimeoutTransport.implOkP info dt rd wr hinfo) as %tr %err Hpost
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
/-- `transport.NewTimeoutTransport.specReadable`, from the axiom. `Stage1.etcdMain_run` (`crash/m1/EtcdMainLinked.lean`)
passes it to the member's `NewServer`. -/
theorem transport.NewTimeoutTransport.wp_proofReadable :
    transport.NewTimeoutTransport.specReadable (GF := GF) (hG := hG) := by
  unfold transport.NewTimeoutTransport.specReadable transport.NewTimeoutTransport.specErr
  simp only [func_unfold]
  intro info dt rd wr hinfo
  wp_start
  wp_apply (transport.NewTimeoutTransport.implOk info dt rd wr hinfo) as %tr %err Hpost
  iapply HΦ
  icases Hpost with (H | ⟨%h, #Ht, #Htok⟩)
  · ileft; iexact H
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
