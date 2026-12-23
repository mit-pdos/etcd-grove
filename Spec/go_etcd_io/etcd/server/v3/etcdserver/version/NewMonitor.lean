/-
`version.NewMonitor` (`server/etcdserver/version/`): #102 item 11, 2026-12-22. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.version.MonitorDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.version.Assumptions]

/-- **`NewMonitor(lg, sv)`** (`monitor.go:48`): a monitor of the server `sv`. -/
abbrev version.NewMonitor.spec : Prop :=
  ∀ (lg : Loc) (sv : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.version ∗ zapLoggerOk lg }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.version.NewMonitor)) (Val #lg)) (Val #sv))
  {{ (m : Loc), RET #m; version.isMonitor m sv }}

end spec

end EtcdGrove
end Perennial
