/-
`version.Monitor.UpdateClusterVersionIfNeeded` (`server/etcdserver/version/`): #102 item 11, 2026-12-22. Lean-first (no Rocq counterpart).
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

/-- **`m.UpdateClusterVersionIfNeeded()`** (`monitor.go:56`): calls `UpdateClusterVersion` at most once, with a version a member may propose (`monitorServerOk`'s premise), and returns some error. -/
abbrev version.Monitor.UpdateClusterVersionIfNeeded.spec : Prop :=
  ∀ (Tok : IProp GF) (m : Loc) (sv : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.version ∗ version.isMonitor m sv ∗ version.monitorServerOk Tok sv ∗ Tok }}
    (App (Val (m @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.version.Monitor.ty @!! go!"UpdateClusterVersionIfNeeded")) (Val #()))
  {{ (err : GoInterface), RET #err; Tok }}

end spec

end EtcdGrove
end Perennial
