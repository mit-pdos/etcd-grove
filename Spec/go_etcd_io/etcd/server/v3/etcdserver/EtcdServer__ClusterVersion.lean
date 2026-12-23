/-
`s.ClusterVersion()` (`server.go`): `nil` without a cluster, else `s.cluster.Version()`.
Lean-first (no Rocq counterpart); srvBuildGap's rows (2026-10-17): `start`'s `clusterVersionOk`
from the cluster's `Version` contract (`clusterVersionMono`, `bootstrap`'s).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvStart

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

/-- `s.ClusterVersion()`, its `cluster` field `cl` (read-only) meeting `clusterVersionMono`:
`nil` or a read-only version; with the apply thread's share of the version slot lent, `nil` exactly
when the share says the version is not set (AR-8, 2026-12-02: until then `nil` until the version is
known, non-`nil` from then on). (#102 item 10, 2026-12-22) The version's `major.minor` is `3.0` or this
server's (`apply.clusterMMOk`). -/
abbrev EtcdServer.ClusterVersion.spec : Prop :=
  ∀ (s cl : Loc) (h : Option (GName × Bool)),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      srvClusterAddr s ↦□ cl ∗ clusterVersionMono cl ∗ membership.rcVerTok cl h }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"ClusterVersion")) (Val #()))
  {{ (v : Loc), RET #v; (⌜v = null⌝ ∨
      ⌜v ≠ null⌝ ∗ ∃ x : github_com.Masterminds.semver.v3.Version, v ↦□ x ∗ ⌜apply.clusterMMOk x⌝) ∗
      membership.rcVerTok cl h ∗ ⌜membership.verRet v h⌝ }}

end spec

end EtcdGrove
end Perennial
