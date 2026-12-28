/-
`transport.NewTimeoutTransport(info, dialtimeoutd, rdtimeoutd, wtimeoutd)` (`timeout_transport.go`):
the trust boundary (`go.etcd.io/etcd/client/pkg/v3/transport` is names-only; the HTTP boundary's,
D39). rafthttp's round trippers (`NewRoundTripper`, `newStreamRoundTripper`, `util.go`) are this
call (rafthttpfix, 2026-11-20: until then each was an axiom of its own). Lean-first.
-/
module

public import Spec.errors.ErrReadable
public import Spec.errors.ErrOf
public import Proof.net.http.Boundary
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Base
public import GeneratedProof.go_etcd_io.etcd.client.pkg.v3.transport
public import Proof.go_etcd_io.etcd.client.pkg.v3.transport.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.client.pkg.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`NewTimeoutTransport(info, dt, rd, wr)`**: an error, or an `*http.Transport` that is a round
tripper of every network `H` (`□ ∀ H, http.roundTripperOk H rt`; T5(b) (i), 2026-12-05, coordinator-E
#89 7440624053: until then `∀ H` bound the triple, so a caller chose one network before the call).

Against etcd's `client/pkg/transport/timeout_transport.go` (the fork's pin): `NewTransport(info, dt)`
(an `*http.Transport` with `info`'s TLS configuration, `info.ClientConfig()`, or the error of reading
its certificates),
`MaxIdleConnsPerHost` set, and its `Dial` a `rwTimeoutDialer` (a `net.Dialer` with the dial timeout,
whose connections set read and write deadlines `rd`, `wr` before each read and write when non-zero).
Go's `http.Transport` is a client of the HTTP boundary (`http.roundTripperOk`'s docstring: a
`RoundTrip` fails, with a `net/http` error, or returns the response a handler run of the request
wrote, or one the server made itself; a deadline only makes more `RoundTrip`s and reads fail, which
the predicate allows). (http-boundary-fix, 2026-11-14) Its `RoundTrip` replays a request Go deems
replayable (`http.onceOnly` false: a `GET`) on a reused connection whose response read fails, which
may run the request's handler twice: only a handler of a request never replayed receives the
request's ticket (`http.reqTicketOnce`), `examples/premisefix/httpreplay`. The ghost network `H`
does not enter the Go code, so one transport is a round tripper of every `H` (the post's `∀ H`): its `RoundTrip` takes the host's
registration (`httpProtoAt`), which ties `H` to the server.

(2026-11-25, `notes/axiom-review/transport-emptycn.md`) For a `TLSInfo` with no certificate and no
key file (`transport.tlsEmpty`, Go's `info.Empty()`), the only kind etcd's examples configure: its
`ClientConfig` loads no certificate (`transport.tlsEmpty`'s docstring). Until then the spec covered
every `TLSInfo`, false of Go in two ways: with `EmptyCN` set, `ClientConfig` reads the certificate file
a second time and dereferences `pem.Decode`'s block unchecked, so a file rewritten between the two reads
panics (`issues/etcd-transport-emptycn-cert-reread-panic.md`); and with a certificate and `AllowedCN`,
`baseConfig` logs a warning through `info.Logger`, which panics on a zero `&zap.Logger{}`. -/
abbrev transport.NewTimeoutTransport.spec : Prop :=
  ∀ (info : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo) (dt rd wr : w64),
  transport.tlsEmpty info →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport }}
    (App (App (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.transport.NewTimeoutTransport))
      (Val #info)) (Val #dt)) (Val #rd)) (Val #wr))
  {{ (tr : Loc) (err : GoInterface), RET (PairV #tr #err);
      ⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
        □ ∀ H : http.HttpNet GF,
          http.roundTripperOk H (interface.mkOk (go.GoType.PointerType _root_.Perennial.net.http.Transport.ty) #tr) }}

/-- `spec` with `Er` of the error in the place of `err ≠ nil` (`Spec/errors/ErrOf.lean`): at `errNe` it is `spec` (p2-su-err). -/
abbrev transport.NewTimeoutTransport.specErr (Er : GoInterface → IProp GF) : Prop :=
  ∀ (info : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo) (dt rd wr : w64),
  transport.tlsEmpty info →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport }}
    (App (App (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.transport.NewTimeoutTransport))
      (Val #info)) (Val #dt)) (Val #rd)) (Val #wr))
  {{ (tr : Loc) (err : GoInterface), RET (PairV #tr #err);
      Er err ∨ ⌜err = GoInterface.nil⌝ ∗
        □ ∀ H : http.HttpNet GF,
          http.roundTripperOk H (interface.mkOk (go.GoType.PointerType _root_.Perennial.net.http.Transport.ty) #tr) }}

/-- `specErr` with a premise `T` of the `TLSInfo` besides `transport.tlsEmpty` (p2-mainlibs, 2026-12-28): at
`fun _ => True` it is `specErr`. The callers that give `NewTimeoutTransport` the member's peer `TLSInfo` take it at
`transport.tlsNone`, where the call returns no error (`specReadable`). -/
abbrev transport.NewTimeoutTransport.specErrT (T : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo → Prop)
    (Er : GoInterface → IProp GF) : Prop :=
  ∀ (info : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo) (dt rd wr : w64),
  transport.tlsEmpty info → T info →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.transport }}
    (App (App (App (App (Val (@! go_etcd_io.etcd.client.pkg.v3.transport.NewTimeoutTransport))
      (Val #info)) (Val #dt)) (Val #rd)) (Val #wr))
  {{ (tr : Loc) (err : GoInterface), RET (PairV #tr #err);
      Er err ∨ ⌜err = GoInterface.nil⌝ ∗
        □ ∀ H : http.HttpNet GF,
          http.roundTripperOk H (interface.mkOk (go.GoType.PointerType _root_.Perennial.net.http.Transport.ty) #tr) }}

/-- **`NewTimeoutTransport`'s error can be read** at a `TLSInfo` with no certificate, key or CA file, no local address and
`EmptyCN` false (`transport.tlsNone`), the member's peer `TLSInfo`: there it returns no error (the axiom
`transport.NewTimeoutTransport.implOk`'s first conjunct, p2-mainlibs, 2026-12-28, coordinator-E #102 8139051641), so any
predicate of the error holds of it. Proved: `transport.NewTimeoutTransport.wp_proofReadable`. (p2-su-err, 2026-12-24, until
then: `specErr errReadable` at every `transport.tlsEmpty` `TLSInfo`, a hypothesis of the specs that say `NewServer`'s
error can be read, since the axiom said only that the error is not `nil`; `notes/specs-only/ledger.md`, 2026-12-24,
"NewServer's error can be read", and 2026-12-28.) -/
abbrev transport.NewTimeoutTransport.specReadable : Prop :=
  transport.NewTimeoutTransport.specErrT transport.tlsNone errReadable (GF := GF) (hG := hG)

end spec

end EtcdGrove
end Perennial
