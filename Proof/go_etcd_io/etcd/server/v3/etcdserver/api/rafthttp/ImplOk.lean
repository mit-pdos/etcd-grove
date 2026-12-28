/-
**rafthttp's names-only `addPeerToProber` over an `opaque` body** (etcd-grove#94 N batch, 2026-12-15;
coordinator-E's batch plan 7742304004). The function the proofs call but goose does not translate, whose
axiom named the table entry (`rafthttp.addPeerToProber.wp_proof`), is goose `trusted`
(`Code/go_etcd_io/etcd/server/v3/etcdserver/api/rafthttp.toml`): its body is an `opaque
addPeerToProber.impl` (`TrustedCode/go_etcd_io/etcd/server/v3/etcdserver/api/rafthttp.lean`), the same in
every semantics instance, to which the package's `Assumptions` pin the entry (`FuncUnfold`).
`rafthttp.addPeerToProber.implSpec impl` is `rafthttp.addPeerToProber.spec` with the body `impl` in place
of the entry, the axiom `rafthttp.addPeerToProber.implOk` is `implSpecP impl` at the sealed predicates' literals, and
`rafthttp.addPeerToProber.wp_proof : rafthttp.addPeerToProber.spec` (`addPeerToProber.lean`) is a theorem
from it, taking rafthttp's `Assumptions`. Witness: `ImplOkWitness.lean`. (Before the pin the spec was
false, of any prober and vector: `notes/specs-only/ledger.md`, 2026-12-15.)
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.addPeerToProber
public import Proof.net.http.Preds

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.api
open scoped http

section implOk
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `rafthttp.addPeerToProber.spec` of the body `impl` in place of the table entry (etcd-grove#94 N
batch). -/
abbrev rafthttp.addPeerToProber.implSpec (impl : val) : Prop :=
  ∀ (lg : Loc) (p : GoInterface) (id : GoString) (us : GoSlice) (dq : DFrac) (ss : List GoString)
    (name : GoString) (h : Loc),
  ss ≠ [] → (∀ s ∈ ss, types.plainPeerURL s) → utf8Valid id → EtcdGrove.prometheus.histVecOk (GF := GF) h [go!"To"] →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp ∗
      zapLoggerOrNil lg ∗ probing.proberOk p ∗ us ↦*{dq} ss ∗
      (□ ∀ s, ⌜s ∈ ss⌝ -∗ ∃ (a : GoString) (P : http.Proto GF), ⌜s = go!"http://" ++ a⌝ ∗ http.httpProtoAt a P) }}
    (App (App (App (App (App (App (Val impl) (Val #lg)) (Val #p))
      (Val #id)) (Val #us)) (Val #name)) (Val #h))
  {{ RET #(); us ↦*{dq} ss }}

/-- `rafthttp.addPeerToProber.implSpec` over the predicates `Q` (`http.HttpPreds`, as `leasehttp.ClientDo.implSpecP`). -/
abbrev rafthttp.addPeerToProber.implSpecP (impl : val) (Q : http.HttpPreds GF) : Prop :=
  ∀ (lg : Loc) (p : GoInterface) (id : GoString) (us : GoSlice) (dq : DFrac) (ss : List GoString)
    (name : GoString) (h : Loc),
  ss ≠ [] → (∀ s ∈ ss, types.plainPeerURL s) → utf8Valid id → EtcdGrove.prometheus.histVecOk (GF := GF) h [go!"To"] →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp ∗
      zapLoggerOrNil lg ∗ probing.proberOk p ∗ us ↦*{dq} ss ∗
      (□ ∀ s, ⌜s ∈ ss⌝ -∗ ∃ (a : GoString) (P : http.Proto GF), ⌜s = go!"http://" ++ a⌝ ∗ http.httpProtoAtP Q a P) }}
    (App (App (App (App (App (App (Val impl) (Val #lg)) (Val #p))
      (Val #id)) (Val #us)) (Val #name)) (Val #h))
  {{ RET #(); us ↦*{dq} ss }}

include sem in
/-- **Trust boundary** (rafthttp stage 6c, D39, the user's choice; until etcd-grove#94 the axiom
`rafthttp.addPeerToProber.wp_proof`, over the table entry): `addPeerToProber` (`probing_status.go:41-58`)
builds the probe URLs (`us[i] + ProbingPrefix`, reading `us`), adds them to the prober `p`
(`github.com/xiang90/probing`, untranslated; `NewProber`'s, `probing.proberOk`: its `AddHTTP` records the
target and starts a goroutine that `GET`s them on the transport's round tripper, its `Status` returns the
target's status), and, if the prober has the peer, starts `monitorProbingStatus`, a goroutine that logs and
observes `h.WithLabelValues(id)` (`h` a one-label vector, `id` valid UTF-8: it does not panic): neither
calls into `Raft`, and neither panics, whatever the answer. The prober's goroutine does write on the network: until the target
is removed, and possibly after (a request in flight goes on, and its `select` may take a tick that is ready), it sends
`GET http://a/raft/probing` by `RoundTrip` (no redirect is followed), which is why each address's protocol must admit it.
Assumes the answer fits in memory: of a `200`, `json.Decoder` buffers the whole first value with no limit, and the model has no
memory bound.
(2026-12-25, approved, #102 8068917929) Each URL is `http://` and an address set to an HTTP protocol that this process reaches with
no proxy (`http.httpProtoAt`): the goroutine's `GET`s go there, by etcd's transport, whose `Proxy` is
`http.ProxyFromEnvironment` (`client/pkg/transport/transport.go:42`), and every HTTP protocol admits them (`http.namesOnlyReq`).
Until then false: the `GET` could be written on an address whose protocol is not HTTP, or, with `HTTP_PROXY` set, on the proxy
(`examples/axiomcx/proberproxy`). Stated over the
literal record of the sealed predicates (`http.httpPredsLit`), so that it names each opaque it speaks of (pin gate G-6);
`rafthttp.addPeerToProber.implOk_lit` is `implSpec`. -/
axiom rafthttp.addPeerToProber.implOk
    [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Assumptions] :
  rafthttp.addPeerToProber.implSpecP (GF := GF) (hG := hG)
    _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.addPeerToProber.impl
    (httpPredsLit : http.HttpPreds GF)

/-- `rafthttp.addPeerToProber.implOk` as `implSpec` of the body (`rfl` of the predicates). -/
theorem rafthttp.addPeerToProber.implOk_lit
    [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Assumptions] :
    rafthttp.addPeerToProber.implSpec (GF := GF) (hG := hG)
      _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.addPeerToProber.impl :=
  rafthttp.addPeerToProber.implOk

end implOk

end EtcdGrove
end Perennial
