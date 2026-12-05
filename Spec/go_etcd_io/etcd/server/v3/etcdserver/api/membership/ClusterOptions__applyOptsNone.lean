/-
`(*membership.ClusterOptions).applyOpts(opts)` of no option (`cluster_opts.go:32-36`; #85, 2026-12-04:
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

/-- **`co.applyOpts(opts)`** of no option (`opts` read-only, empty): nothing is written (`co`'s
`maxLearners` is unchanged, by framing). -/
abbrev membership.ClusterOptions.applyOpts.specNone : Prop :=
  ∀ (co : Loc) (opts : GoSlice),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗ opts ↦*□ ([] : List GoFunc) }}
    (App (Val (co @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.membership.ClusterOptions.ty @!! go!"applyOpts")) (Val #opts))
  {{ RET #(); True }}

end spec

end EtcdGrove
end Perennial
