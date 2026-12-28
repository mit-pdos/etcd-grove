/-
**What the interim bootstrap axioms assume of the HTTP boundary, over a reading `Q`** (etcd-grove#94 pinH,
interp-reach, 2026-12-16; ledger of that date, "bootstrap axioms over `Q`"). The interim bootstrap axioms
(`bootstrap.wp_proofRestart`; until 2026-12-28 also `wp_proofOne`, `wp_proofUnserved`, `wp_proof_dist`) are stated for every reading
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
  net/textproto and needs no premise), at every network: `http.ClientGet_implOk`'s (at an `*http.Transport`, `bootstrap.clientGetQ`), `http.ReadAll_resp_okP`'s and
  `http.RespClose_implOk`'s statements at `Q`. The retired axioms at clusters with other members took it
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

/-- **`http.ClientGet_implOk`'s statement at `Q`, for a client whose round tripper is an `*http.Transport` `t`**
(the round tripper's dynamic type a term of the statement instead of a premise on a quantified interface): the
case `bootstrap` uses, its `http.Client{Transport: prt}` over the `*http.Transport` `rafthttp.NewRoundTripper` returns
(`cluster_util.go:73-74`, `bootstrap.go:72`). `http.ClientGet_implSpecP` at `rt := interface.mkOk (*http.Transport) #t`
(`bootstrap.clientGetQ_of`), so it claims no more; stated so that the pin gate resolves the round tripper's
`RoundTrip` call to `*http.Transport`'s (no `dyn-cb .RoundTrip` finding on the axioms taking it). (#94 pin32 G3,
2026-12-17) The round tripper the call takes and the error it returns are marked `callerSupplied` (meaning unchanged,
`callerSupplied P := P`): in the axioms that take `peerGetQ` as a hypothesis, the round tripper is the hypothesis `rtQ`'s
(passed through, as their `Prt` slot) and the error is this hypothesis's (`http.ClientGet_implOk`'s statement, witnessed),
values an axiom's own hypothesis gives (`notes/axiom-review/pin32.md`). -/
def bootstrap.clientGetQ (Q : http.HttpPreds GF) (H : http.HttpNet GF) : Prop :=
  ∀ (c t : Loc) (tmo : w64) (cr : GoFunc) (a path : GoString),
    http.urlHostOk a → path.head? = some (W8 47) → http.urlPathPlain path →
    ¬ go!"/members/promote/" <+: path →
    ⊢ {{ isPkgInit (PROP := IProp GF) pkg_id.net.http ∗
          http.clientAt c (interface.mkOk (go.GoType.PointerType _root_.Perennial.net.http.Transport.ty) #t) tmo cr ∗
          http.redirLastOk cr ∗
          callerSupplied (http.roundTripperOkP Q H (interface.mkOk (go.GoType.PointerType _root_.Perennial.net.http.Transport.ty) #t)) ∗
          http.httpProtoAtP Q a (H.proto a) }}
        (App (App (Val _root_.Perennial.net.http.Client.Get.impl) (Val #c))
          (Val #(go!"http://" ++ a ++ path)))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
          ⌜err ≠ GoInterface.nil⌝ ∗ callerSupplied (http.errStrOk err) ∨
          ⌜err = GoInterface.nil⌝ ∗ ∃ (γk : GName) (st : w64) (rd : GoInterface),
            http.respAt resp st rd (fun hc => ∃ hs, (H.proto a).rhdr (http.getReq a path) hs ∧ http.srvView hs hc) ∗
            (□ ∃ w, (H.proto a).resp (http.getReq a path) γk st w) ∗
            http.respReaderP Q H rd (http.getReq a path) γk st [] ∗ http.respCloserP Q rd }}

theorem bootstrap.clientGetQ_of (Q : http.HttpPreds GF) (H : http.HttpNet GF)
    (h : http.ClientGet_implSpecP (GF := GF) (hG := hG) _root_.Perennial.net.http.Client.Get.impl Q H) :
    bootstrap.clientGetQ Q H :=
  fun c t tmo cr a path h1 h2 h3 h4 => h c _ ⟨_, #t⟩ tmo cr a path rfl rfl h1 h2 h3 h4

/-- `bootstrap.clientGetQ`'s, `http.ReadAll_resp_okP`'s and `http.RespClose_implOk`'s statements at `Q`, at every
network (see the file header). -/
abbrev bootstrap.peerGetQ (Q : http.HttpPreds GF) : Prop :=
  ∀ H : http.HttpNet GF,
    bootstrap.clientGetQ Q H ∧
    http.ReadAll_resp_specP (GF := GF) (hG := hG) Q H ∧
    http.RespClose_implSpecP (GF := GF) (hG := hG) _root_.Perennial.net.http.noBody.Close.impl
      _root_.Perennial.net.http.body.Close.impl _root_.Perennial.net.http.bodyEOFSignal.Close.impl
      _root_.Perennial.net.http.gzipReader.Close.impl _root_.Perennial.net.http.cancelTimerBody.Close.impl Q H

end defs

end EtcdGrove
end Perennial
