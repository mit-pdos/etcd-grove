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

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.client.pkg.v3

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

include sem in
/-- **Trust boundary**: `transport.NewTimeoutTransport.spec` of the `opaque` body
`go_etcd_io.etcd.client.pkg.v3.transport.NewTimeoutTransport.impl` (`TrustedCode/`, goose `trusted`; etcd-grove#94
batch S, 2026-12-16), to which the package's `Assumptions` pin the table entry, with net/http's `Assumptions` pinning
the returned `*Transport`'s `RoundTrip` to `Transport.RoundTrip.impl`. Until then the axiom
`transport.NewTimeoutTransport.wp_proof` over the entry itself, which an instance could bind to another body. Why it is
true of the Go code: the spec's docstring. -/
axiom transport.NewTimeoutTransport.implOk [_root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.Assumptions]
    [_root_.Perennial.net.http.Assumptions] :
    transport.NewTimeoutTransport.implSpec (GF := GF) (hG := hG)
      _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.NewTimeoutTransport.impl

end proof

section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.Assumptions]
variable [http_sem : _root_.Perennial.net.http.Assumptions]

/-- `transport.NewTimeoutTransport.spec` from the axiom on the body the `Assumptions` pin the entry to. -/
theorem transport.NewTimeoutTransport.wp_proof :
    transport.NewTimeoutTransport.spec (GF := GF) (hG := hG) := by
  unfold transport.NewTimeoutTransport.spec
  simp only [func_unfold]
  exact transport.NewTimeoutTransport.implOk

end link

end EtcdGrove
end Perennial
