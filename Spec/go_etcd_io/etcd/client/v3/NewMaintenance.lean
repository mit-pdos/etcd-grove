/-
`clientv3.NewMaintenance(c)` (`client/v3/maintenance.go`, translated since 2026-11-22; item 5: `newClient` calls it). Lean-first (no Rocq
counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvMaintenance

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- The primary stub uses the existing connection and call options. The
dial closure creates a new stub for a single endpoint when called. -/
abbrev NewMaintenance.spec : Prop :=
  ∀ (c conn : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
    clientCoreAt c ∗ clientKVAtS c conn }}
    (App (Val (@! go_etcd_io.etcd.client.v3.NewMaintenance)) (Val #c))
  {{ (v : GoInterface), RET #v; ∃ mp : Loc, ⌜mp ≠ null ∧
      v = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.maintenance.ty) #mp⌝ ∗
    maintenanceObjS c mp conn }}

end spec

end EtcdGrove
end Perennial
