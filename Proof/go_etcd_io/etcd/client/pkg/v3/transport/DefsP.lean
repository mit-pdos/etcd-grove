/-
The vocabulary of `transport`'s specs over a reading `Q : http.HttpPreds GF` of the HTTP boundary's sealed predicates
(etcd-grove#94 pinH, interp-reach, 2026-12-16): `transport.peerRtOkP Q`, `transport.peerRtOk` over `Q`, and
`transport.NewTimeoutTransport.implSpec`/`implSpecP` (moved here from `NewTimeoutTransport.lean`, unchanged, so that a
spec can take `implSpecP` as a premise without importing a proof). The interim bootstrap axioms are stated for every
`Q` with `implSpecP … Q` (`Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrap{One,Restart,Unserved}.lean`): a statement
over `Q` reaches none of the sealed opaques through its definitions (pin gate G-6, `interp-reach`).
-/
module

public import Proof.go_etcd_io.etcd.client.pkg.v3.transport.Defs
public import Proof.net.http.Preds
public import Spec.go_etcd_io.etcd.client.pkg.v3.transport.NewTimeoutTransport

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.client.pkg.v3
open scoped http

section peerRtP
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `transport.peerRtOk` over the predicates `Q` (`http.roundTripperOkP Q` in place of `http.roundTripperOk`). -/
def transport.peerRtOkP (Q : http.HttpPreds GF) (rt : GoInterface) : IProp GF :=
  iprop(∃ t : Loc,
    ⌜rt = interface.mkOk (go.GoType.PointerType _root_.Perennial.net.http.Transport.ty) #t⌝ ∗
    □ ∀ H : http.HttpNet GF,
      http.roundTripperOkP Q H (interface.mkOk (go.GoType.PointerType _root_.Perennial.net.http.Transport.ty) #t))

instance transport.peerRtOkP_persistent (Q : http.HttpPreds GF) (rt : GoInterface) :
    Persistent (transport.peerRtOkP (GF := GF) Q rt) := by
  unfold transport.peerRtOkP; infer_instance

/-- At the literal record, `transport.peerRtOk` (`rfl`, as `http.roundTripperOkP_lit`). -/
theorem transport.peerRtOkP_lit :
    transport.peerRtOkP (httpPredsLit : http.HttpPreds GF) = transport.peerRtOk := rfl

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
(`timeout_transport.go:27`, `NewTransport`'s `&http.Transport{...}`), which `CloseIdleConnections` takes. The `transportOk`
conjunct claims more, and is true of Go: `NewTimeoutTransport` returns `NewTransport`'s non-nil `&http.Transport{`
(client/pkg/v3 `transport/transport.go:41`, `timeout_transport.go:27-51`, at the etcd pin `319645612`), and
`CloseIdleConnections` on it returns (go1.27.3 `net/http/transport.go:949-987`). -/
abbrev transport.NewTimeoutTransport.implSpecP (impl rtImpl : val) (Q : http.HttpPreds GF) : Prop :=
  ∀ (info : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo) (dt rd wr : w64),
  transport.tlsEmpty info →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport }}
    (App (App (App (App (Val impl) (Val #info)) (Val #dt)) (Val #rd)) (Val #wr))
  {{ (tr : Loc) (err : GoInterface), RET (PairV #tr #err);
      ⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
        (□ ∀ H : http.HttpNet GF, http.transportRtOkP Q H rtImpl tr) ∗ http.transportOkP Q tr }}

/-- **`transport.NewTimeoutTransport.implSpecP` whose error can be read** (2026-12-26, approved, #102 8088818225): `errReadable err` in place of
`err ≠ nil`; the premise and the success are the same. etcd's main searches the error for a `*DiscoveryError` and logs it with `zap.Error`.

True of Go: with no certificate and no key, `NewTransport` (`transport/transport.go:27`) fails with an error of `os.ReadFile` (`*fs.PathError`), of
`x509.ParseCertificate` (`*errors.errorString`), or of `net.ResolveTCPAddr` (`*net.AddrError`, `*net.DNSError`, whose chain can hold a context's error).
This assumes that the program leaves `net.DefaultResolver` alone (the axiom's docstring). None has `Format` or
`Errors`, each unwraps to at most one error, and `Error()` returns. -/
abbrev transport.NewTimeoutTransport.implSpecRd (impl rtImpl : val) (Q : http.HttpPreds GF) : Prop :=
  ∀ (info : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo) (dt rd wr : w64),
  transport.tlsEmpty info →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport }}
    (App (App (App (App (Val impl) (Val #info)) (Val #dt)) (Val #rd)) (Val #wr))
  {{ (tr : Loc) (err : GoInterface), RET (PairV #tr #err);
      errReadable err ∨ ⌜err = GoInterface.nil⌝ ∗
        (□ ∀ H : http.HttpNet GF, http.transportRtOkP Q H rtImpl tr) ∗ http.transportOkP Q tr }}

open Iris.ProofMode in
/-- `implSpecP` from `implSpecRd`: an error that can be read is not `nil`. -/
theorem transport.NewTimeoutTransport.implSpecP_of_rd (impl rtImpl : val) (Q : http.HttpPreds GF)
    (h : transport.NewTimeoutTransport.implSpecRd (hG := hG) impl rtImpl Q) :
    transport.NewTimeoutTransport.implSpecP (hG := hG) impl rtImpl Q := by
  intro info dt rd wr hinfo
  iintro %Φ Hp HΦ
  iapply h info dt rd wr hinfo $$ Hp
  inext
  iintro %tr %err Hpost
  iapply HΦ
  icases Hpost with (Hr | H)
  · ileft
    cases err with
    | nil => iunfold errReadable at Hr; iexfalso; iexact Hr
    | ok ii => ipureintro; intro hc; cases hc
  · iright; iexact H

end peerRtP

end EtcdGrove
end Perennial
