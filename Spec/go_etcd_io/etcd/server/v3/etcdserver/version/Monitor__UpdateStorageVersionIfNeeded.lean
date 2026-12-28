/-
`version.Monitor.UpdateStorageVersionIfNeeded` (`server/etcdserver/version/`): #102 item 11 stage 2, 2026-12-22. Lean-first (no Rocq
counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.version.StorageMonitorDefs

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

/-- **`m.UpdateStorageVersionIfNeeded()`** (`monitor.go:108`): calls `UpdateStorageVersion` at most once, with the `major.minor.0` of the
cluster version it read (`storageServerOk`'s premise); its error is logged. -/
abbrev version.Monitor.UpdateStorageVersionIfNeeded.spec : Prop :=
  ∀ (Tok : IProp GF) (m : Loc) (sv : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.version ∗ version.isMonitor m sv ∗
      version.storageServerOk Tok sv ∗ Tok }}
    (App (Val (m @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.version.Monitor.ty @!! go!"UpdateStorageVersionIfNeeded")) (Val #()))
  {{ RET #(); Tok }}

end spec

end EtcdGrove
end Perennial
