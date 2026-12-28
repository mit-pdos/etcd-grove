/-
`Deployment.DiscoveryService()`: the discovery service's cluster as a deployment of its own (`Deployment.discoveryService`,
`TopLevelDefs.lean`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.Defs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment.Base
@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : deployment.Assumptions]

/-- Of a Go value `v` holding `d`, `v.DiscoveryService()` returns a Go value holding `d.discoveryService`. -/
abbrev Deployment.DiscoveryService.spec : Prop :=
  ∀ (v : deployment.Deployment) (d : Deployment),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment ∗
      deploymentRepr v d }}
    (App (Val #(methods deployment.Deployment.ty go!"DiscoveryService" #v)) (Val #()))
  {{ (v' : deployment.Deployment), RET #v'; deploymentRepr v' d.discoveryService }}

end spec

end etcd_dist
end EtcdGrove
end Perennial
