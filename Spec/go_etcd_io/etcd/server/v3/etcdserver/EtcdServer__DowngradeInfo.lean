/-
`s.DowngradeInfo()` (`server.go:655`): `s.cluster.DowngradeInfo()`. Lean-first (no Rocq
counterpart); #85 (2026-12-04), the downgrade handler's read.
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

/-- **`s.DowngradeInfo()`**, its `cluster` field `cl` (read-only) a cluster (`isRaftCluster`): a
fresh `*DowngradeInfo`, owned, of some target version and some `Enabled`, an enabled one's target `version.targetOk` (#102 item 11, 2026-12-22). -/
abbrev EtcdServer.DowngradeInfo.spec : Prop :=
  ∀ (s cl : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvClusterAddr s ↦□ cl ∗ membership.isRaftCluster cl }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"DowngradeInfo")) (Val #()))
  {{ (d : Loc), RET #d; ∃ (tv : GoString) (en : Bool),
      d ↦ go_etcd_io.etcd.server.v3.etcdserver.version.DowngradeInfo.mk tv en ∗ ⌜en = true → version.targetOk tv⌝ }}

end spec

end EtcdGrove
end Perennial
