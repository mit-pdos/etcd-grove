/- Lean-first (no Rocq counterpart).

`dist.WellFormed(d)` (`examples/k8s/dist/deploy.go`): every k8s machine's first step; `nil` only for a
well-formed deployment.

**The triple:** of a Go value `v` holding the deployment `d` (`deploymentRepr`, read-only),
`WellFormed(v)` returns an error, `nil` only if `d.WellFormed` (`DeploymentDefs.lean`). Soundness only: the
spec does not say that a well-formed deployment is accepted (`TestWellFormed` shows it is). The fips140
setting off: etcd-dist's `deployment.WellFormed`'s premise (the member ids' SHA-1). K12 step S2 (Scope §3.2).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.DeploymentDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI
open github_com.mit_pdos.etcd_grove.examples.k8s

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : dist.Assumptions]

/-- See the file header. -/
abbrev WellFormed.spec : Prop :=
  ∀ (v : dist.Deployment) (d : Deployment),
  crypto.fips140.GodebugFips140Off →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.dist ∗
      deploymentRepr v d }}
    (App (Val (@! dist.WellFormed)) (Val #v))
  {{ (err : GoInterface), RET #err; ⌜err = interface.nil → d.WellFormed⌝ }}

end spec

end k8s_dist
end EtcdGrove
end Perennial
