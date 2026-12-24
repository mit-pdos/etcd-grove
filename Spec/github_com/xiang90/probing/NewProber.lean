/- The prober's target map and round tripper. The calling transport always
supplies its own round tripper, so NewProber never reads DefaultTransport. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BaseApply
public import GeneratedProof.github_com.xiang90.probing
public import Proof.net.http.Boundary
public import Perennial.Golang.Theory.Chan.Idioms.Broadcast
public import Perennial.Proof.sync.Base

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

/-- If AddHTTP sees a duplicate id, the monitor can start on the old
status. It needs the live status lock in addition to the right to stop the
target. The status lock protects every field written by record or recordFailure. -/
def probing.measurements (s : Loc) : IProp GF :=
  iprop(∃ (rtt total lost : w64) (ok : Bool) (err : GoInterface) (diff : w64),
    structFieldRef github_com.xiang90.probing.status go!"srtt" s ↦ rtt ∗
    structFieldRef github_com.xiang90.probing.status go!"total" s ↦ total ∗
    structFieldRef github_com.xiang90.probing.status go!"loss" s ↦ lost ∗
    structFieldRef github_com.xiang90.probing.status go!"health" s ↦ ok ∗
    structFieldRef github_com.xiang90.probing.status go!"err" s ↦ err ∗
    structFieldRef github_com.xiang90.probing.status go!"clockdiff" s ↦ diff ∗
    http.errStrOk err)

/-- A target still in the map can be stopped exactly once. Its probe and
monitor may retain the read-only field and listen for the close. -/
def probing.target (s : Loc) : IProp GF :=
  iprop(∃ (c : Loc) (γ : ChanNames),
    structFieldRef github_com.xiang90.probing.status go!"stopC" s ↦□ c ∗
    ownBroadcastChan c γ iprop(True) .Pending ∗ ⌜s ≠ null⌝ ∗
    ∃ γs, sync.isMutex γs (structFieldRef github_com.xiang90.probing.status go!"mu" s)
      (probing.measurements s))

/-- Remove deletes one entry and RemoveAll replaces the map. Both operations
retain the mutex until they have closed the corresponding channels. -/
def probing.targets (p : Loc) : IProp GF :=
  iprop(∃ (m : Loc) (M : GMap GoString Loc),
    structFieldRef github_com.xiang90.probing.prober go!"targets" p ↦ m ∗
    m ↦$ M ∗ [∗map] _id ↦ s ∈ M, probing.target s)

/-- The concrete receiver and the immutable round tripper field tie a probe
to the same transport that the caller supplied to NewProber. -/
def probing.newProberRet (p rt : GoInterface) : IProp GF :=
  iprop(∃ l γ,
    ⌜l ≠ null ∧ p = interface.mkOk (go.GoType.PointerType github_com.xiang90.probing.prober.ty) #l⌝ ∗
    structFieldRef github_com.xiang90.probing.prober go!"tr" l ↦□ rt ∗
    sync.isMutex γ (structFieldRef github_com.xiang90.probing.prober go!"mu" l) (probing.targets l))

instance probing.newProberRet_persistent (p rt : GoInterface) :
    Persistent (probing.newProberRet (GF := GF) p rt) := by
  unfold probing.newProberRet; infer_instance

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

/-- **A prober `NewProber(rt)` returned** (persistent; etcd-grove#94 prober, 2026-12-18): `NewProber`'s post.
`p` is an interface value whose `RemoveAll()` returns (`Transport.Stop`'s), and (D43 M5a, 2026-10-26, the
user's decision) whose `Remove(id)` returns some error (`Transport.removePeer`'s, which ignores it); and it is
the one `NewProber(rt)` returned (`probing.newProberRet p rt`). It says nothing of `rt`: a caller that has
`probing.rtProbeOk rt` makes it a `probing.proberOk p` (`rafthttp.proberOk_of_newProberOk`), when preparing to start probes. -/
def probing.newProberOk (p rt : GoInterface) : IProp GF :=
  iprop(∃ ti : GoInterfaceOk, ⌜p = GoInterface.ok ti⌝ ∗
    {{ True }} (App (Val #(methods ti.ty go!"RemoveAll" ti.v)) (Val #())) {{ RET #(); True }} ∗
    (∀ id : GoString, {{ True }} (App (Val #(methods ti.ty go!"Remove" ti.v)) (Val #id))
      {{ (e : GoInterface), RET #e; True }}) ∗
    probing.newProberRet p rt)

instance probing.newProberOk_persistent (p rt : GoInterface) :
    Persistent (probing.newProberOk (GF := GF) p rt) := by
  unfold probing.newProberOk; infer_instance

/-- **A prober** (`probing.Prober`, an interface): its `RemoveAll()` returns (`Transport.Stop`'s),
and (D43 M5a, 2026-10-26, the user's decision) its `Remove(id)` returns some error
(`Transport.removePeer`'s, which ignores it). (#94 N batch, 2026-12-15) And it is one `NewProber`
returned (`probing.newProberRet`), what `rafthttp.addPeerToProber` takes. (etcd-grove#94 prober,
2026-12-18, coordinator-E 7844330556) Over a round tripper `probing.rtProbeOk` admits: the round
tripper's contract, which the probes' goroutines rest on, is part of the prober. `NewProber`'s post is
`probing.newProberOk p rt` (the same without the round tripper's contract), which with
`probing.rtProbeOk rt` gives this (`rafthttp.proberOk_of_newProberOk`). -/
def probing.proberOk (p : GoInterface) : IProp GF :=
  iprop(∃ ti : GoInterfaceOk, ⌜p = GoInterface.ok ti⌝ ∗
    {{ True }} (App (Val #(methods ti.ty go!"RemoveAll" ti.v)) (Val #())) {{ RET #(); True }} ∗
    (∀ id : GoString, {{ True }} (App (Val #(methods ti.ty go!"Remove" ti.v)) (Val #id))
      {{ (e : GoInterface), RET #e; True }}) ∗
    ∃ rt : GoInterface, probing.newProberRet p rt ∗ probing.rtProbeOk rt)

instance probing.proberOk_persistent (p : GoInterface) : Persistent (probing.proberOk (GF := GF) p) := by
  unfold probing.proberOk; infer_instance

end defs

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`probing.NewProber(rt)`**: a prober `NewProber(rt)` returned (`probing.newProberOk`), a `*prober`
(`prober.go:31-39` at probing `a49e3df8f510`: `p := &prober{...}; ...; return p`; the dynamic type pinned since
etcd-grove#94 dyn, 2026-12-15, so that its `RemoveAll`/`Remove` are that type's methods).
(etcd-grove#94 prober, 2026-12-18, coordinator-E 7844330556) Until then its post was `probing.proberOk` of
any `rt`, and `proberOk`'s consumer `rafthttp.addPeerToProber` claimed the probes' goroutines do not panic,
false of a nil `*http.Transport` (`notes/axiom-review/prober-roundtripper.md`); now the post names `rt`
(`probing.newProberRet p rt`) and the caller adds the round tripper's contract (`probing.rtProbeOk rt`) to
make the `proberOk` `addPeerToProber` takes. -/
abbrev probing.NewProber.spec : Prop :=
  ∀ (rt : GoInterface), rt ≠ interface.nil →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.xiang90.probing }}
    (App (Val (@! _root_.Perennial.github_com.xiang90.probing.NewProber)) (Val #rt))
  {{ (l : Loc), RET #(interface.mkOk (go.GoType.PointerType _root_.Perennial.github_com.xiang90.probing.prober.ty) #l);
      probing.newProberOk (interface.mkOk (go.GoType.PointerType _root_.Perennial.github_com.xiang90.probing.prober.ty) #l) rt }}

end spec

end EtcdGrove
end Perennial
