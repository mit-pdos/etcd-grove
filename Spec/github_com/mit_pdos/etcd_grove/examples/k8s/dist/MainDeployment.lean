/- Lean-first (no Rocq counterpart).

`MainDeployment(d, j, obs)` (`examples/k8s/dist/deploy.go`): workload `j`'s orchestrator machine (K12 S4).
**The triple:** of a Go value `v` holding `d` (`deploymentRepr`), with fips140 off (`WellFormed`'s), the
machine's pure facts, from its thread token, an observer whose hooks run and, if `d` is well formed,
workload `j`'s share `orchShareK cO d j` (`DispatchDefs.lean`), it returns (post `True`). The share is
needed only of a well-formed `d`: on a malformed one the program returns at once. **`cO` is a parameter**,
K11's protocol shape (the S1 start design), not designed yet.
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
abbrev MainDeployment.spec (cO : List GoString → IProp GF) : Prop :=
  ∀ [NetProtoGS] (v : dist.Deployment) (d : Deployment) (j : w64) (obs : dist.Observer),
  crypto.fips140.GodebugFips140Off → orchMachinePureK (GF := GF) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.dist ∗
      threadTok ∗ deploymentRepr v d ∗ storeObsOk obs ∗ (⌜d.WellFormed⌝ -∗ orchShareK cO d j) }}
    (App (App (App (Val (@! dist.MainDeployment)) (Val #v)) (Val #j)) (Val #obs))
  {{ (r : dist.Result), RET #r; True }}

end spec

end k8s_dist
end EtcdGrove
end Perennial
