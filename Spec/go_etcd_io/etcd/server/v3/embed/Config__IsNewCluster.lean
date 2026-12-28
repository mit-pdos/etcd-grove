/-
`(*embed.Config).IsNewCluster()` (`server/embed/config.go:1203`). (real start-up, 2026-12-24) Proved in `Proof/go_etcd_io/etcd/server/v3/embed/Config__IsNewCluster.lean`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

/-- **`cfg.IsNewCluster()`**: the cluster state flag is `new`. -/
abbrev embed.Config.IsNewCluster.spec : Prop :=
  ∀ (p : Loc) (dq : DFrac) (c : go_etcd_io.etcd.server.v3.embed.Config),
  {{ (p ↦{dq} c : IProp GF) }}
    (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.embed.Config.ty @!! go!"IsNewCluster")) (Val #()))
  {{ RET #(decide (c.ClusterState' = go!"new")); p ↦{dq} c }}

end spec

end EtcdGrove
end Perennial
