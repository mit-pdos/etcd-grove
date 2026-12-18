/-
`probing.NewProber(rt)`: the trust boundary (`github.com/xiang90/probing` is names-only; rafthttp
stage 6c, `Transport.Start`'s probers, D39: the prober an axiom). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BaseApply
public import GeneratedProof.github_com.xiang90.probing
public import Proof.net.http.Boundary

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

/-- **`p` is a prober `probing.NewProber(rt)` returned** (opaque, pure, so persistent; #94 N batch,
2026-12-15, `notes/specs-only/ledger.md`): the `*prober` `NewProber` allocates (`prober.go:31`), as an
interface value, whose round tripper (the field `p.tr` its probes' goroutines call `RoundTrip` on,
`prober.go:36,62`) is `rt` (`github.com/xiang90/probing` is names-only: the `prober` struct is opaque, so
the field is named through this predicate, not a points-to). Only `NewProber`'s trust-boundary spec
states it (through `probing.proberOk`); what it is for: `rafthttp.addPeerToProber`'s spec claims the
prober's `AddHTTP` and `Status` (and the returned status's methods) return, and its goroutines do not
panic, only of such a prober over a round tripper `probing.rtProbeOk` admits, not of any `Prober`.
(etcd-grove#94 prober, 2026-12-18, coordinator-E 7844330556: until then of `p` alone, with no round
tripper, `notes/axiom-review/prober-roundtripper.md`.) -/
opaque probing.newProberRet (p rt : GoInterface) : Prop

/-- **A round tripper the prober's probes may use** (persistent; etcd-grove#94 prober, 2026-12-18,
coordinator-E 7844330556): an `*http.Transport` etcd built (`http.transportOk`, which only
`transport.NewTimeoutTransport`'s spec produces, through `http.roundTripperOk`: what
`rafthttp.NewRoundTripper` and `newStreamRoundTripper` return, `transport.peerRtOk`). What the prober's
goroutine needs of it (xiang90/probing `prober.go:62-75`: `resp, err := p.tr.RoundTrip(req)`, then, when
`err == nil`, `resp.StatusCode`, `resp.Body.Close()`, `resp.Body` decoded): `RoundTrip` returns an error
or a non-nil response with a non-nil `Body`. True of such a transport (go1.27.3 `net/http/client.go`
`RoundTripper`'s contract, which `Transport.RoundTrip` keeps: "RoundTrip must always return a non-nil
error or a non-nil response"; `Response.Body`: "The http Client and Transport guarantee that Body is
always non-nil"); false of a nil `*http.Transport` (`roundtrip.go:30-31`, "transport is nil"), of a
round tripper returning `(nil, nil)` or a response with a nil `Body`, which `NewProber`'s spec took
until then. -/
def probing.rtProbeOk (rt : GoInterface) : IProp GF :=
  iprop(∃ tr : Loc,
    ⌜rt = interface.mkOk (go.GoType.PointerType _root_.Perennial.net.http.Transport.ty) #tr⌝ ∗
    http.transportOk tr)

instance probing.rtProbeOk_persistent (rt : GoInterface) : Persistent (probing.rtProbeOk (GF := GF) rt) := by
  unfold probing.rtProbeOk; infer_instance

/-- **A prober** (`probing.Prober`, an interface): its `RemoveAll()` returns (`Transport.Stop`'s),
and (D43 M5a, 2026-10-26, the user's decision) its `Remove(id)` returns some error
(`Transport.removePeer`'s, which ignores it). `probing.NewProber` returns one. (#94 N batch,
2026-12-15) And it is one `NewProber` returned (`probing.newProberRet`), what
`rafthttp.addPeerToProber` takes. (etcd-grove#94 prober, 2026-12-18, coordinator-E 7844330556) Over a
round tripper `probing.rtProbeOk` admits: the round tripper's contract, which the probes' goroutines
rest on, is part of the prober. -/
def probing.proberOk (p : GoInterface) : IProp GF :=
  iprop(∃ ti : GoInterfaceOk, ⌜p = GoInterface.ok ti⌝ ∗
    {{ True }} (App (Val #(methods ti.ty go!"RemoveAll" ti.v)) (Val #())) {{ RET #(); True }} ∗
    (∀ id : GoString, {{ True }} (App (Val #(methods ti.ty go!"Remove" ti.v)) (Val #id))
      {{ (e : GoInterface), RET #e; True }}) ∗
    ∃ rt : GoInterface, ⌜probing.newProberRet p rt⌝ ∗ probing.rtProbeOk rt)

instance probing.proberOk_persistent (p : GoInterface) : Persistent (probing.proberOk (GF := GF) p) := by
  unfold probing.proberOk; infer_instance

end defs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`probing.NewProber(rt)`**: a prober (`probing.proberOk`), a `*prober` (`prober.go:31-39` at
probing `a49e3df8f510`: `p := &prober{...}; ...; return p`; the dynamic type pinned since
etcd-grove#94 dyn, 2026-12-15, so that `proberOk`'s `RemoveAll`/`Remove` are that type's methods).
(etcd-grove#94 prober, 2026-12-18, coordinator-E 7844330556) Of a round tripper `probing.rtProbeOk`
admits, kept as the prober's (`p.tr = rt`, `prober.go:36`): until then of any `rt`, and `proberOk`'s
consumer `rafthttp.addPeerToProber` claimed the probes' goroutines do not panic, false of a nil
`*http.Transport` (`notes/axiom-review/prober-roundtripper.md`). -/
abbrev probing.NewProber.spec : Prop :=
  ∀ (rt : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.xiang90.probing ∗ probing.rtProbeOk rt }}
    (App (Val (@! _root_.Perennial.github_com.xiang90.probing.NewProber)) (Val #rt))
  {{ (l : Loc), RET #(interface.mkOk (go.GoType.PointerType _root_.Perennial.github_com.xiang90.probing.prober.ty) #l);
      probing.proberOk (interface.mkOk (go.GoType.PointerType _root_.Perennial.github_com.xiang90.probing.prober.ty) #l) }}

end spec

end EtcdGrove
end Perennial
