/-
`checkLeader(lg, srv, serializable)` (`server/etcdserver/api/etcdhttp/health.go`).
Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Base
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Leader

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

/-- The member's own view of the leader, once: healthy, or "RAFT NO LEADER" (never of a serializable check). -/
abbrev etcdhttp.checkLeader.spec : Prop :=
  ∀ (lg s : Loc) (serializable : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp ∗ zapLoggerOk lg ∗ srvLeadInv s }}
    (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.checkLeader)) (Val #lg)) (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.EtcdServer.ty) #s))) (Val #serializable))
  {{ (h : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Health), RET #h;
      ⌜h = ⟨go!"true", go!""⟩ ∨ serializable = false ∧ h = ⟨go!"false", go!"RAFT NO LEADER"⟩⌝ }}

end spec

end EtcdGrove
end Perennial
