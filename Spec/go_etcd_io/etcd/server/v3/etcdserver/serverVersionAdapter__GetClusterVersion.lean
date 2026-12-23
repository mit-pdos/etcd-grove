/-
`(*serverVersionAdapter).GetClusterVersion` (`server/etcdserver/adapters.go`): the cluster's version for the version monitor (#102 item 11, 2026-12-22). Lean-first.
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

/-- **`va.GetClusterVersion()`** on a `*serverVersionAdapter` `va` whose embedded server is `s` (read-only), its `cluster` field
`cl` (read-only) a cluster: nil, or the cluster's version, read-only (`RaftCluster.Version`'s contract), its
`major.minor` `3.0` or this server's (`apply.clusterMMOk`, #102 item 10). -/
abbrev serverVersionAdapter.GetClusterVersion.spec : Prop :=
  ∀ (va s cl : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      structFieldRef serverVersionAdapter go!"EtcdServer" va ↦□ s ∗ srvClusterAddr s ↦□ cl ∗ membership.isRaftCluster cl }}
    (App (Val (va @!! go.GoType.PointerType serverVersionAdapter.ty @!! go!"GetClusterVersion")) (Val #()))
  {{ (cv : Loc), RET #cv; ⌜cv = null⌝ ∨ ∃ x : github_com.Masterminds.semver.v3.Version, cv ↦□ x ∗ ⌜apply.clusterMMOk x⌝ }}

end spec

end EtcdGrove
end Perennial
