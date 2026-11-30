/- Lean-first (no Rocq counterpart).

`NodeDeployment(d, n)` (`examples/k8s/dist/deploy.go`; `nodeProg`'s entry point): the deployment's `n`-th
client machine (K12 S4). **The triple:** of a Go value `v` holding `d`, with fips140 off, from the machine's
thread token and, if `d` is well formed, its share `nodeShareK sN cN d n` (`DispatchDefs.lean`), it does
not panic. **`sN`, `cN` are parameters**, K10's and K11's protocol shapes (the S1 start design), not
designed yet.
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
abbrev NodeDeployment.spec (sN : Workload → w64 → List GoString → List GoString → IProp GF)
    (cN : w64 → List GoString → List GoString → IProp GF) : Prop :=
  ∀ [NetProtoGS] (v : dist.Deployment) (d : Deployment) (n : w64),
  crypto.fips140.GodebugFips140Off →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.dist ∗
      threadTok ∗ deploymentRepr v d ∗ (⌜d.WellFormed⌝ -∗ nodeShareK sN cN d n) }}
    (App (App (Val (@! dist.NodeDeployment)) (Val #v)) (Val #n))
  {{ RET #(); True }}

end spec

end k8s_dist
end EtcdGrove
end Perennial
