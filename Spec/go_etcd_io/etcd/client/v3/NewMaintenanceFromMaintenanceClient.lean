/-
`clientv3.NewMaintenanceFromMaintenanceClient(remote, c)` (`client/v3/maintenance.go`; the in-process client of `v3client.New`, real
start-up P9). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvCtxClient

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

/-- `NewMaintenanceFromMaintenanceClient(remote, c)` of any stub `remote` and a client `c`: a new `*maintenance` over
`remote` with the client's call options and logger, whose `dial` returns `remote` itself, a cancel function that
does nothing, and no error, whatever the endpoint (`maintenanceOver`). Scope: `c` is not nil. -/
abbrev NewMaintenanceFromMaintenanceClient.spec : Prop :=
  ∀ (remote : GoInterface) (c : Loc) (sl : GoSlice),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ ⌜c ≠ null⌝ ∗ clientF c go!"callOpts" ↦□ sl ∗
      isClientLogger c }}
    (App (App (Val (@! go_etcd_io.etcd.client.v3.NewMaintenanceFromMaintenanceClient)) (Val #remote)) (Val #c))
  {{ (v : GoInterface), RET #v; ∃ p : Loc,
      ⌜v = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.client.v3.maintenance.ty) #p⌝ ∗ maintenanceOver p remote sl }}

end spec

end EtcdGrove
end Perennial
