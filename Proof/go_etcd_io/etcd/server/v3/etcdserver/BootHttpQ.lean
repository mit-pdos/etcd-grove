/-
**What the interim bootstrap axioms assume of the HTTP boundary, over a reading `Q`** (etcd-grove#94 pinH,
interp-reach, 2026-12-16; ledger of that date, "bootstrap axioms over `Q`"). The interim bootstrap axioms
(`bootstrap.wp_proofOne`, `wp_proofRestart`, `wp_proofUnserved`, `wp_proof_dist`) are stated for every reading
`Q : http.HttpPreds GF` of the boundary's sealed predicates at which the net/http axioms `bootstrap` reaches hold,
stated at `Q` exactly as net/http states them at `httpPredsLit` (`Proof/net/http/AxiomsCore.lean`,
`Proof/go_etcd_io/etcd/client/pkg/v3/transport/DefsP.lean`). Such a statement names no sealed opaque and reaches none
through its definitions (pin gate G-6, `interp-reach`); at `Q := httpPredsLit` the premises are those axioms
(`BootstrapLitLinked.lean`).

* `bootstrap.rtQ Q`: the round tripper's maker, `transport.NewTimeoutTransport.implOk`'s statement at `Q`
  (`bootstrap.go:72`, `rafthttp.NewRoundTripper`): what every bootstrap axiom's post `transport.peerRtOkP Q` comes from.
* `bootstrap.peerGetQ Q`: the HTTP client calls of `getClusterFromRemotePeers` (`cluster_util.go:69-121`, the
  `GET <peer>/members` of `isMemberBootstrapped` with other members; `etc/link-lean-first-server.txt`'s
  `getClusterFromRemotePeers` line: `Client.Get`, `io.ReadAll` of the body, its `Close`; `Header.Get` is proved over
  net/textproto and needs no premise), at every network: `http.ClientGet_implOk`'s, `http.ReadAll_resp_okP`'s and
  `http.RespClose_implOk`'s statements at `Q`. The axioms at clusters with other members take it
  (`wp_proofUnserved`, `wp_proof_dist`).
-/
module

public import Proof.go_etcd_io.etcd.client.pkg.v3.transport.DefsP
public import Proof.net.http.AxiomsCore

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `transport.NewTimeoutTransport.implOk`'s statement at `Q` (see the file header). -/
abbrev bootstrap.rtQ (Q : http.HttpPreds GF) : Prop :=
  transport.NewTimeoutTransport.implSpecP (GF := GF) (hG := hG)
    _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.transport.NewTimeoutTransport.impl
    _root_.Perennial.net.http.Transport.RoundTrip.impl Q

/-- `http.ClientGet_implOk`'s, `http.ReadAll_resp_okP`'s and `http.RespClose_implOk`'s statements at `Q`, at every
network (see the file header). -/
abbrev bootstrap.peerGetQ (Q : http.HttpPreds GF) : Prop :=
  ∀ H : http.HttpNet GF,
    http.ClientGet_implSpecP (GF := GF) (hG := hG) _root_.Perennial.net.http.Client.Get.impl Q H ∧
    http.ReadAll_resp_specP (GF := GF) (hG := hG) Q H ∧
    http.RespClose_implSpecP (GF := GF) (hG := hG) _root_.Perennial.net.http.noBody.Close.impl
      _root_.Perennial.net.http.body.Close.impl _root_.Perennial.net.http.bodyEOFSignal.Close.impl
      _root_.Perennial.net.http.gzipReader.Close.impl _root_.Perennial.net.http.cancelTimerBody.Close.impl Q H

end defs

end EtcdGrove
end Perennial
