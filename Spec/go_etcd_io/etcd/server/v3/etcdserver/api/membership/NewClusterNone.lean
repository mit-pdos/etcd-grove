/-
`membership.NewCluster(lg, opts...)` of no option (`cluster.go:106-119`; #85, 2026-12-04:
`NewClusterFromMembers(lg, id, membs)`'s). Lean-first.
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

/-- **`NewCluster(lg, opts...)`** with a zap logger and no option: a fresh cluster, owned
(`clusterOwned`), with `maxLearners` `0` (no option: `newClusterOpts`' zero value), no members, the
id `0`. (The `lg == nil` branch is not taken: `zapLoggerOk` says `lg` is not nil.) -/
abbrev membership.NewCluster.specNone : Prop :=
  ∀ (lg : Loc) (opts : GoSlice),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗ zapLoggerOk lg ∗ opts ↦*□ ([] : List GoFunc) }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.api.membership.NewCluster)) (Val #lg)) (Val #opts))
  {{ (c : Loc), RET #c; ⌜c ≠ null⌝ ∗ membership.clusterOwned c (W64 0) ∅ ∅ (W64 0) }}

end spec

end EtcdGrove
end Perennial
