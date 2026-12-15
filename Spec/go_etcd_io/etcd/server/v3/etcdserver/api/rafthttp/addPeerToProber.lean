/-
`addPeerToProber(lg, p, id, us, name, rttSec)` (`probing_status.go`, untranslated; rafthttp stage 6c):
the trust boundary (D39, the user's choice: the prober an axiom). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.Transport
public import Spec.go_uber_org.zap.Defs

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
`/members/promote/` (`http.namesOnlyReq`). -/
abbrev rafthttp.addPeerToProber.spec : Prop :=
  ∀ (lg : Loc) (p : GoInterface) (id : GoString) (us : GoSlice) (dq : DFrac) (ss : List GoString)
    (name : GoString) (h : Loc),
  (∀ s ∈ ss, types.plainPeerURL s) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp ∗
      zapLoggerOrNil lg ∗ us ↦*{dq} ss }}
    (App (App (App (App (App (App (Val (@! rafthttp.addPeerToProber)) (Val #lg)) (Val #p))
      (Val #id)) (Val #us)) (Val #name)) (Val #h))
  {{ RET #(); us ↦*{dq} ss }}

end spec

end EtcdGrove
end Perennial
