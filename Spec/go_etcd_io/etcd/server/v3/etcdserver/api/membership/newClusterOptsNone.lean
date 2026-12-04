/-
`membership.newClusterOpts(opts...)` of no option (`cluster_opts.go:26-30`; #85, 2026-12-04:
`NewClusterFromMembers(lg, id, membs)`'s `NewCluster`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Build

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

/-- **`newClusterOpts(opts...)`** of no option: a fresh `*ClusterOptions` whose `maxLearners` is
`0` (`&ClusterOptions{}`'s: Go's `DefaultMaxLearners`, `1`, is not applied here). -/
abbrev membership.newClusterOpts.specNone : Prop :=
  ∀ (opts : GoSlice),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗ opts ↦*□ ([] : List GoFunc) }}
    (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.membership.newClusterOpts)) (Val #opts))
  {{ (co : Loc), RET #co; structFieldRef go_etcd_io.etcd.server.v3.etcdserver.api.membership.ClusterOptions go!"maxLearners" co ↦ (W64 0) }}

end spec

end EtcdGrove
end Perennial
