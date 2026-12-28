/-
`newStreamRoundTripper(tlsInfo, dialTimeout)` (`util.go`; rafthttp stage 6c, `Transport.Start`'s
round trippers): translated and proved over `transport.NewTimeoutTransport`'s spec since rafthttpfix
(2026-11-20; until then the trust boundary, the HTTP boundary's, D39). Lean-first.
-/
module

public import Spec.errors.ErrOf
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BaseApply
public import Proof.net.http.Boundary
public import GeneratedProof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp
public import Proof.go_etcd_io.etcd.client.pkg.v3.transport.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.api

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`newStreamRoundTripper(tlsInfo, dialTimeout)`** (the streams' round tripper): an error, or a round tripper of
every network `H` whose dynamic type is `*http.Transport` (`transport.peerRtOk`, as `NewRoundTripper`'s; Go's
`util.go`: `return transport.NewTimeoutTransport(tlsInfo, dialTimeout, ConnReadTimeout, ConnWriteTimeout)`), for a
`TLSInfo` with no certificate (`transport.tlsEmpty`, `NewTimeoutTransport`'s premise, 2026-11-25).
(etcd-grove#94 prober, 2026-12-18, coordinator-E 7844330556, `notes/specs-only/ledger.md`) Until then a round
tripper of the one network `H` the caller chose (`http.roundTripperOk H rt`), which does not say it is an
`*http.Transport`: `Transport.Start` now makes `probing.rtProbeOk` of it (`rafthttp.rtProbeOk_of_peerRtOk`), which with
`probing.NewProber`'s post gives the `probing.proberOk` that `rafthttp.addPeerToProber` takes. -/
abbrev rafthttp.newStreamRoundTripper.spec : Prop :=
  ∀ (tls : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo) (dt : w64),
  transport.tlsEmpty tls →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp ∗ startOver }}
    (App (App (Val (@! rafthttp.newStreamRoundTripper)) (Val #tls)) (Val #dt))
  {{ (rt err : GoInterface), RET (PairV #rt #err);
      ⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗ transport.peerRtOk rt }}

/-- `spec` with `Er` of the error in the place of `err ≠ nil` (`Spec/errors/ErrOf.lean`): at `errNe` it is `spec` (p2-su-err). -/
abbrev rafthttp.newStreamRoundTripper.specErr (Er : GoInterface → IProp GF) : Prop :=
  ∀ (tls : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo) (dt : w64),
  transport.tlsEmpty tls →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp ∗ startOver }}
    (App (App (Val (@! rafthttp.newStreamRoundTripper)) (Val #tls)) (Val #dt))
  {{ (rt err : GoInterface), RET (PairV #rt #err);
      Er err ∨ ⌜err = GoInterface.nil⌝ ∗ transport.peerRtOk rt }}

/-- `specErr` with a premise `T` of the `TLSInfo` (`transport.NewTimeoutTransport.specErrT`'s; p2-mainlibs, 2026-12-28):
at `fun _ => True` it is `specErr`. -/
abbrev rafthttp.newStreamRoundTripper.specErrT (T : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo → Prop) (Er : GoInterface → IProp GF) : Prop :=
  ∀ (tls : go_etcd_io.etcd.client.pkg.v3.transport.TLSInfo) (dt : w64),
  transport.tlsEmpty tls → T tls →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp ∗ startOver }}
    (App (App (Val (@! rafthttp.newStreamRoundTripper)) (Val #tls)) (Val #dt))
  {{ (rt err : GoInterface), RET (PairV #rt #err);
      Er err ∨ ⌜err = GoInterface.nil⌝ ∗ transport.peerRtOk rt }}

end spec

end EtcdGrove
end Perennial
