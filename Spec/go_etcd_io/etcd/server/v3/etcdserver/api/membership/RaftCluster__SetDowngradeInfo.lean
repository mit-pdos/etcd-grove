/-
`membership.RaftCluster.SetDowngradeInfo(d, shouldApplyV3)` (`cluster.go:809-817`): under the lock, with
`shouldApplyV3` the backend's save of the record, then `c.downgradeInfo = d`. Until 2026-12-08 names only
(`apply.isClusterRest`'s row trusted); since cluster-writers proved over its body. Lean-first (no Rocq
counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The backend's downgrade-record save (`c.be`, the interface `bi`, `MustSaveDowngradeToBackend(d)`), by
the caller's triple from `Ps` to `Qs`, reading the record `d` (read-only, holding `di`; persistent). -/
def membership.beSaveDgOk (bi : GoInterfaceOk) (d : Loc)
    (di : go_etcd_io.etcd.server.v3.etcdserver.version.DowngradeInfo) (Ps Qs : IProp GF) : IProp GF :=
  iprop(□ ({{ Ps ∗ d ↦□ di }}
    (App (Val #(methods bi.ty go!"MustSaveDowngradeToBackend" bi.v)) (Val #d))
    {{ RET #(); Qs }}))

instance membership.beSaveDgOk_persistent (bi : GoInterfaceOk) (d : Loc)
    (di : go_etcd_io.etcd.server.v3.etcdserver.version.DowngradeInfo) (Ps Qs : IProp GF) :
    Persistent (membership.beSaveDgOk (GF := GF) bi d di Ps Qs) := by
  unfold membership.beSaveDgOk; infer_instance

/-- **`c.SetDowngradeInfo(d, v3)`** (cluster-writers, 2026-12-08) on a cluster at any side condition `RM`,
of a record `d` the caller owns (holding `di`; `DowngradeInfoSet`'s fresh `&d`): the record becomes
read-only (the cluster's downgrade slot keeps it, `rcDgSlot`: nothing writes it afterwards); with `v3` it
calls the backend's save of the record (`c.be`, an interface `bi` read-only, the caller's triple from `Ps`
to `Qs`), then sets `c.downgradeInfo = d`, under the lock. (#102 item 11, 2026-12-22) If the record is enabled, its target is
one the version monitor may take (`version.targetOk`, the slot's). -/
abbrev membership.RaftCluster.SetDowngradeInfo.spec : Prop :=
  ∀ (c : Loc) (RM : membership.RcSide GF) (d : Loc)
    (di : go_etcd_io.etcd.server.v3.etcdserver.version.DowngradeInfo) (v3 : Bool) (dqb : DFrac)
    (bi : GoInterfaceOk) (Ps Qs : IProp GF),
  (di.Enabled' = true → version.targetOk di.TargetVersion') →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      membership.isRaftClusterG c RM ∗ d ↦ di ∗ membership.rcBeAddr c ↦{dqb} GoInterface.ok bi ∗
      (if v3 then iprop(membership.beSaveDgOk bi d di Ps Qs ∗ Ps) else iprop(True)) }}
    (App (App (Val (c @!! go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!!
      go!"SetDowngradeInfo")) (Val #d)) (Val #v3))
  {{ RET #(); membership.rcBeAddr c ↦{dqb} GoInterface.ok bi ∗ (if v3 then Qs else iprop(True)) }}

end spec

end EtcdGrove
end Perennial
