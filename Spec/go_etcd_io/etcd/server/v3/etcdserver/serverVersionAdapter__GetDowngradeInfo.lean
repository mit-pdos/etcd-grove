/-
`va.GetDowngradeInfo()` (`adapters.go:64`): `va.cluster.DowngradeInfo()`, the embedded `*EtcdServer`'s
cluster's. Lean-first (d4-status-srv, 2026-12-21: the maintenance server's `Status` reports it).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplier

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`va.GetDowngradeInfo()`** on a `*serverVersionAdapter` `va` whose embedded server is `s` (read-only),
its `cluster` field `cl` (read-only) a cluster (`isRaftCluster`): a fresh `*DowngradeInfo`, owned, of some
target version, not enabled (`EtcdServer.DowngradeInfo`'s contract, `version.dgRecOk`; #102 item 10, 2026-12-22). -/
abbrev serverVersionAdapter.GetDowngradeInfo.spec : Prop :=
  ∀ (va s cl : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      structFieldRef serverVersionAdapter go!"EtcdServer" va ↦□ s ∗
      srvClusterAddr s ↦□ cl ∗ membership.isRaftCluster cl }}
    (App (Val (va @!! go.GoType.PointerType serverVersionAdapter.ty @!! go!"GetDowngradeInfo")) (Val #()))
  {{ (d : Loc), RET #d; ∃ (tv : GoString) (en : Bool),
      d ↦ go_etcd_io.etcd.server.v3.etcdserver.version.DowngradeInfo.mk tv en ∗ ⌜version.dgRecOk en tv⌝ }}

end spec

end EtcdGrove
end Perennial
