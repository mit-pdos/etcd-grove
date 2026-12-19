/-
**rafthttp's names-only `addPeerToProber` over an `opaque` body** (etcd-grove#94 N batch, 2026-12-15;
coordinator-E's batch plan 7742304004). The function the proofs call but goose does not translate, whose
axiom named the table entry (`rafthttp.addPeerToProber.wp_proof`), is goose `trusted`
(`Code/go_etcd_io/etcd/server/v3/etcdserver/api/rafthttp.toml`): its body is an `opaque
addPeerToProber.impl` (`TrustedCode/go_etcd_io/etcd/server/v3/etcdserver/api/rafthttp.lean`), the same in
every semantics instance, to which the package's `Assumptions` pin the entry (`FuncUnfold`).
`rafthttp.addPeerToProber.implSpec impl` is `rafthttp.addPeerToProber.spec` with the body `impl` in place
of the entry, the axiom `rafthttp.addPeerToProber.implOk` is `implSpec impl`, and
`rafthttp.addPeerToProber.wp_proof : rafthttp.addPeerToProber.spec` (`addPeerToProber.lean`) is a theorem
from it, taking rafthttp's `Assumptions`. Witness: `ImplOkWitness.lean`. (Before the pin the spec was
false, of any prober and vector: `notes/specs-only/ledger.md`, 2026-12-15.)
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.addPeerToProber

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.api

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
      zapLoggerOrNil lg ∗ probing.proberOk p ∗ us ↦*{dq} ss }}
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
touches anything the proofs track (no call into `Raft`, no message), and neither panics. -/
axiom rafthttp.addPeerToProber.implOk
    [_root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Assumptions] :
  rafthttp.addPeerToProber.implSpec (GF := GF) (hG := hG)
    _root_.Perennial.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.addPeerToProber.impl

end implOk

end EtcdGrove
end Perennial
