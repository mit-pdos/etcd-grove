/-
`membership.RaftCluster.Version` (`cluster.go:580-587`): under the lock, nil, or a fresh parse of
`c.version`'s rendering. Lean-first (no Rocq counterpart); prove-ps2-bootstage1, 2026-11-23 (#34 stage
1): until then names-only, its contracts trusted clauses of `bootOk` (`clusterVersionMono`,
`lease.clusterOk`, `isCluster`'s `Version` row).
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

/-- `c.Version()` of the cluster `c` (`isRaftCluster`): nil, or a version, read-only
(`semver.MustParse`'s fresh result); (AR-8, 2026-12-02, `notes/axiom-review/recover-translated.md`)
with the apply thread's share of the version slot lent (`rcVerTok c (some (γcv, b))`, given back), nil
exactly when `b` is false (`verRet`). Until AR-8, at the version name `γcv` with a monotone witness
`monoNatLbOwn γcv 1` (`known`), which `Recover` loading an image without a version broke. (#102 item 11,
2026-12-22) A cluster with a version keeps one (`verKept`): a later call lent what this one gives answers a version.
(#102 item 10, 2026-12-22) The version's `major.minor` is `3.0` or this server's (`apply.clusterMMOk`). -/
abbrev membership.RaftCluster.Version.spec : Prop :=
  ∀ (c : Loc) (h : Option (GName × Bool)),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      membership.isRaftCluster c ∗ membership.rcVerTok c h }}
    (App (Val (c @!! go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!! go!"Version"))
      (Val #()))
  {{ (v : Loc), RET #v; (⌜v = null⌝ ∨
      ⌜v ≠ null⌝ ∗ ∃ x : github_com.Masterminds.semver.v3.Version, v ↦□ x ∗ ⌜apply.clusterMMOk x⌝) ∗
      membership.rcVerTok c h ∗ ⌜membership.verRet v h⌝ ∗ membership.verKept c v }}

end spec

end EtcdGrove
end Perennial
