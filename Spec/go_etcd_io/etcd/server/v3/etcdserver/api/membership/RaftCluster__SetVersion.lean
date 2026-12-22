/-
`membership.RaftCluster.SetVersion(ver, onSet, shouldApplyV3)` (`cluster.go:589-622`): under the lock, a log
line, `c.version = ver`, the downgrade check, with `shouldApplyV3` the backend's save of the version, the
version gauges, the version-change notification and `onSet(c.lg, ver)`. Until 2026-12-08 names only
(`apply.isClusterRest`'s row trusted); since cluster-writers proved over its body. Lean-first (no Rocq
counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Defs
public import Proof.go_etcd_io.etcd.pkg.v3.notify.Defs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The backend's version save (`c.be`, the interface `bi`, `MustSaveClusterVersionToBackend(ver)`), by the
caller's triple from `Ps` to `Qs`, reading the version `ver` (read-only, pointing to `x`; persistent). -/
def membership.beSaveVerOk (bi : GoInterfaceOk) (ver : Loc) (x : github_com.Masterminds.semver.v3.Version)
    (Ps Qs : IProp GF) : IProp GF :=
  iprop(□ ({{ Ps ∗ ver ↦□ x }}
    (App (Val #(methods bi.ty go!"MustSaveClusterVersionToBackend" bi.v)) (Val #ver))
    {{ RET #(); Qs }}))

instance membership.beSaveVerOk_persistent (bi : GoInterfaceOk) (ver : Loc)
    (x : github_com.Masterminds.semver.v3.Version) (Ps Qs : IProp GF) :
    Persistent (membership.beSaveVerOk (GF := GF) bi ver x Ps Qs) := by
  unfold membership.beSaveVerOk; infer_instance

/-- **`c.SetVersion(ver, onSet, v3)`** (cluster-writers, 2026-12-08) with the apply thread's share of the
version slot (`rcVerAppAt c γcv b`, which holds the cluster's lock: the writers of `c.version` hold it), of
a version `ver` (read-only, pointing to `x`) that `semver.MustParse` gives for the string `s`
(`semver.parse s = some x`) and that this server accepts (`semverAtMostServer s`:
`MustDetectDowngrade(lg, MustParse(version.Version), c.version)` panics above the server's version, before
the `shouldApplyV3` test, `cluster.go:609-611`): it takes the lock, logs (the logger `c.lg`, a zap logger,
and the cluster id read-only; the local id the lock's), sets `c.version = ver` (the slot now at `b :=
true`), with `v3` calls the backend's save of the version (`c.be`, an interface `bi` read-only, the caller's
triple from `Ps` to `Qs`), sets the version gauges (`ClusterVersionMetrics`, membership's package fact),
calls `c.versionChanged.Notify()` if it is not nil (read-only, nil or a notifier; notify's package
initialization is membership's import's) and the callback `onSet(c.lg, ver)` (the caller's triple), under the lock.
(#102 item 11, 2026-12-22) The caller also lends the apply thread's half of the `version` field
(`membership.clusterVerTie`'s), given back at `ver`. -/
abbrev membership.RaftCluster.SetVersion.spec : Prop :=
  ∀ (c : Loc) (γcv : GName) (b : Bool) (ver : Loc) (x : github_com.Masterminds.semver.v3.Version)
    (s : GoString) (onSet : GoFunc) (v3 : Bool) (lg : Loc) (cid : w64) (n : Loc) (dqb : DFrac)
    (bi : GoInterfaceOk) (Ps Qs : IProp GF) (vp : Loc),
  semver.parse s = some x → apply.semverAtMostServer s → ver ≠ null →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      membership.rcVerAppAt c γcv b ∗ membership.rcVersionAddr c ↦{DFrac.own (1 : Qp).half} vp ∗ ver ↦□ x ∗
      membership.rcLgAddr c ↦□ lg ∗ zapLoggerOk lg ∗ membership.rcCidAddr c ↦□ cid ∗
      membership.rcVersionChangedAddr c ↦□ n ∗
      (⌜n = null⌝ ∨ isNotifier n) ∗
      □ ({{ True }} (App (App (Val #onSet) (Val #lg)) (Val #ver)) {{ RET #(); True }}) ∗
      membership.rcBeAddr c ↦{dqb} GoInterface.ok bi ∗
      (if v3 then iprop(membership.beSaveVerOk bi ver x Ps Qs ∗ Ps) else iprop(True)) }}
    (App (App (App (Val (c @!! go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!!
      go!"SetVersion")) (Val #ver)) (Val #onSet)) (Val #v3))
  {{ RET #(); membership.rcVerAppAt c γcv true ∗ membership.rcVersionAddr c ↦{DFrac.own (1 : Qp).half} ver ∗
      membership.rcBeAddr c ↦{dqb} GoInterface.ok bi ∗
      (if v3 then Qs else iprop(True)) }}

end spec

end EtcdGrove
end Perennial
