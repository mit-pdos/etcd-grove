/- Lean-first (no Rocq counterpart).

`Orchestrator(d, j)` (`examples/k8s/dist/deploy.go`; `orchProg`'s entry point): `MainDeployment` with an
observer that does nothing (K12 S4). **The triple:** as `MainDeployment.spec`'s, without the observer.
**`cO` is a parameter**, K11's protocol shape (the S1 start design), not designed yet.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.DispatchDefs

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Net k8s client etcd_dist
open github_com.mit_pdos.etcd_grove.examples.k8s

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : dist.Assumptions]

/-- See the file header. -/
abbrev Orchestrator.spec (cO : List GoString → IProp GF) : Prop :=
  ∀ [NetProtoGS] (v : dist.Deployment) (d : Deployment) (j : w64),
  crypto.fips140.GodebugFips140Off → orchMachinePureK (GF := GF) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.dist ∗
      threadTok ∗ deploymentRepr v d ∗ (⌜d.WellFormed⌝ -∗ orchShareK cO d j) }}
    (App (App (Val (@! dist.Orchestrator)) (Val #v)) (Val #j))
  {{ RET #(); True }}

end spec

end k8s_dist
end EtcdGrove
end Perennial
