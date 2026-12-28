/-
The vocabulary of `transport`'s specs (`go.etcd.io/etcd/client/pkg/v3/transport`, names-only).
-/
module

public import GeneratedProof.go_etcd_io.etcd.client.pkg.v3.transport
public import Proof.net.http.Boundary

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.client.pkg.v3

section defs
variable [GooseExts]

/-- **`info.Empty()`**: no certificate and no key file (`client/pkg/transport/listener.go:216-218`,
`info.CertFile == "" && info.KeyFile == ""`; `""` as the zero `GoString`), the TLS configuration of a plain-HTTP peer.
(2026-11-25, `notes/axiom-review/transport-emptycn.md`) The client configuration of such an `info`
(`ClientConfig`) loads no certificate: a `tls.Config` with its server name, its CA pool if
`TrustedCAFile` is set, and, with `EmptyCN`, the error of reading the file `""`. With a certificate it
calls `baseConfig`, which reads the files, logs through `info.Logger`, and installs the handshake
callbacks, and `EmptyCN` re-reads the certificate and dereferences `pem.Decode`'s block unchecked
(`issues/etcd-transport-emptycn-cert-reread-panic.md`): a trust-boundary spec covering that path
would have to state what each of these needs. -/
def transport.tlsEmpty (info : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo) : Prop :=
  info.CertFile' = (zeroValDef : GoString) ∧ info.KeyFile' = (zeroValDef : GoString)

/-- **No certificate, key or CA file, no local address, and `EmptyCN` false** (p2-mainlibs, 2026-12-28, coordinator-E
#102 8139051641): a `TLSInfo` at which `NewTimeoutTransport` returns no error (`transport.NewTimeoutTransport.implOk`'s
first conjunct; Go's three error sites, `client/pkg/transport/listener.go:576-581` (the CA pool of `TrustedCAFile`),
`listener.go:588-610` (`EmptyCN`) and `transport.go:34-38` (resolving `LocalAddr`), are each guarded by one of these
fields). The member's peer `TLSInfo` is one (`etcd_dist.SrvCfgOpts.Ok.noTLSN`). -/
def transport.tlsNone (info : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo) : Prop :=
  info.CertFile' = (zeroValDef : GoString) ∧ info.KeyFile' = (zeroValDef : GoString) ∧
  info.TrustedCAFile' = (zeroValDef : GoString) ∧ info.LocalAddr' = (zeroValDef : GoString) ∧ info.EmptyCN' = false

theorem transport.tlsNone_empty {info : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo} (h : transport.tlsNone info) :
    transport.tlsEmpty info :=
  ⟨h.1, h.2.1⟩

end defs

section peerRt
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A round tripper `NewTimeoutTransport` made** (persistent; T5(b) (i) of `notes/ttlhttp-plan.md`,
2026-12-05, coordinator-E #89 7440624053): an `*http.Transport`, a round tripper of every network `H`
(`http.roundTripperOk`: the network is ghost, and the Go value is the same whichever `H` a client
uses it at). `rafthttp.NewRoundTripper`'s post, `bootstrap`'s `prt` (`bootOk`'s `"#Hprt"`) and the
server's `peerRt` (`srvPeerRt`), which `LeaseRenew` and `leaseTimeToLive` forward over at the peers'
network.
(etcd-grove#94 dyn, 2026-12-15) Stated with the round tripper's value `interface.mkOk (ptr http.Transport) #t` in
`roundTripperOk` (until then `rt`, with `⌜∃ t, rt = …⌝` beside it): the same proposition, written so that the
receiver of the `RoundTrip` it claims has its dynamic type as a fact (`methods (ptr http.Transport) "RoundTrip"`, a fixed
table entry, not `methods ti.ty …`). True of Go: `rafthttp.NewRoundTripper` returns
`transport.NewTimeoutTransport`'s `*http.Transport` (`server/etcdserver/api/rafthttp/util.go:47-51`,
`client/pkg/transport/timeout_transport.go:27`). -/
def transport.peerRtOk (rt : GoInterface) : IProp GF :=
  iprop(∃ t : Loc,
    ⌜rt = interface.mkOk (go.GoType.PointerType _root_.Perennial.net.http.Transport.ty) #t⌝ ∗
    □ ∀ H : http.HttpNet GF,
      http.roundTripperOk H (interface.mkOk (go.GoType.PointerType _root_.Perennial.net.http.Transport.ty) #t))

instance transport.peerRtOk_persistent (rt : GoInterface) :
    Persistent (transport.peerRtOk (GF := GF) rt) := by
  unfold transport.peerRtOk; infer_instance

end peerRt

end EtcdGrove
end Perennial
