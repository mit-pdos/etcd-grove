/-
`deployment.clusterWellFormed(d)`: `WellFormed`'s condition on one cluster, its workloads and client machines (all of `d`
but its discovery service). As `WellFormed.lean`: `nil` only if `d.ClusterWellFormed` (`TopLevelDefs.lean`); a well-formed
deployment may be refused. The fips140 setting off: `NewMember`'s premise. Lean-first.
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

/-- See the file header. -/
abbrev clusterWellFormed.spec : Prop :=
  ∀ (v : deployment.Deployment) (d : Deployment),
  crypto.fips140.GodebugFips140Off →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.deployment ∗ deploymentRepr v d }}
    (App (Val (@! deployment.clusterWellFormed)) (Val #v))
  {{ (err : GoInterface), RET #err; ⌜err = interface.nil → d.ClusterWellFormed⌝ }}

end spec

end etcd_dist
end EtcdGrove
end Perennial
