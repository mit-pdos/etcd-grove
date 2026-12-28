/-
Register a peer with the HTTP prober and monitor its status (probing_status.go).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Transport
public import Spec.go_uber_org.zap.Defs
public import Proof.encoding.json.Registry
public import Spec.github_com.xiang90.probing.NewProber
public import Proof.github_com.prometheus.client_golang.prometheus.Labels
public import Proof.github_com.prometheus.client_golang.prometheus.VecOk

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

/-- **`addPeerToProber(lg, p, id, us, name, rttSec)`**: it returns, `us` only read.
(peer-exclusion, 2026-12-12) Takes `∀ s ∈ ss, types.plainPeerURL s` (no path on any peer URL), so the
prober's background `GET <u >/raft/probing` always has path `/raft/probing` and never falls under
`/members/promote/` (`http.namesOnlyReq`). (#94 N batch, 2026-12-15, `notes/specs-only/ledger.md`:
until then false, of any `p` and `h`) Takes a prober `NewProber` returned (`probing.proberOk p`:
`p.AddHTTP`/`p.Status` panic on a nil `p`, `probing_status.go:47-49`), and, for
`monitorProbingStatus`'s `rttSecProm.WithLabelValues(id)` (`:92`), a vector of the one label `To`
(until #94 interp9, 2026-12-18, `prometheus.vecLabels h`: built by `NewHistogramVec`; since then
`prometheus.histVecOk h ["To"]`, its `WithLabelValues` with one valid UTF-8 value returning an observer whose
`Observe` returns, which is all `monitorProbingStatus` does with it) and a valid UTF-8 `id`. (#94
7754372658, 2026-12-15) And at least one URL (`ss ≠ []`): the prober's goroutine `GET`s
`endpoints[pinned]` (`probing` `prober.go:59`), which panics on an empty list after the first tick.
(2026-12-25, approved, #102 8068917929: `notes/specs-only/ledger.md`) And that each URL is `http://` and an address `a` set to an HTTP
protocol, to which this process uses no HTTP proxy (`http.httpProtoAt a P`, which has `http.proxyOk a`): the prober's
goroutine sends `GET http://a/raft/probing` with the transport's round tripper, whose `Proxy` is
`http.ProxyFromEnvironment`. Without it, it writes on the proxy `HTTP_PROXY` names, or on an address that does not
speak HTTP (`examples/axiomcx/proberproxy`). -/
abbrev rafthttp.addPeerToProber.spec : Prop :=
  ∀ (lg : Loc) (p : GoInterface) (id : GoString) (us : GoSlice) (dq : DFrac) (ss : List GoString)
    (name : GoString) (h : Loc),
  ss ≠ [] → (∀ s ∈ ss, types.plainPeerURL s) → utf8Valid id → EtcdGrove.prometheus.histVecOk (GF := GF) h [go!"To"] →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp ∗
      zapLoggerOrNil lg ∗ probing.proberOk p ∗ us ↦*{dq} ss ∗
      (□ ∀ s, ⌜s ∈ ss⌝ -∗ ∃ (a : GoString) (P : http.Proto GF), ⌜s = go!"http://" ++ a⌝ ∗ http.httpProtoAt a P) }}
    (App (App (App (App (App (App (Val (@! rafthttp.addPeerToProber)) (Val #lg)) (Val #p))
      (Val #id)) (Val #us)) (Val #name)) (Val #h))
  {{ RET #(); us ↦*{dq} ss }}

/-- The direct decoder needs the read-only nil codec observation retained
by a process that never calls SetCodec. The ordinary caller still has
to supply this additional fact. -/
abbrev rafthttp.addPeerToProber.directSpec : Prop :=
  ∀ (lg : Loc) (p : GoInterface) (id : GoString) (us : GoSlice) (dq : DFrac) (ss : List GoString)
    (name : GoString) (h : Loc),
  ss ≠ [] → (∀ s ∈ ss, types.plainPeerURL s) → utf8Valid id → EtcdGrove.prometheus.histVecOk (GF := GF) h [go!"To"] →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp ∗
      encoding.json.codecDirect ∗ zapLoggerOrNil lg ∗ probing.proberOk p ∗ us ↦*{dq} ss ∗
      (□ ∀ s, ⌜s ∈ ss⌝ -∗ ∃ (a : GoString) (P : http.Proto GF), ⌜s = go!"http://" ++ a⌝ ∗ http.httpProtoAt a P) }}
    (App (App (App (App (App (App (Val (@! rafthttp.addPeerToProber)) (Val #lg)) (Val #p))
      (Val #id)) (Val #us)) (Val #name)) (Val #h))
  {{ RET #(); us ↦*{dq} ss }}

end spec

end EtcdGrove
end Perennial
