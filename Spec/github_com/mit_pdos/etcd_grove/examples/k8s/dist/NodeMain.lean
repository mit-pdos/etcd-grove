/- Lean-first (no Rocq counterpart).

`NodeMain(w, c, addrs, eps)` (`examples/k8s/dist/dist.go`): workload `w`'s client machine `c` (K12 S4).
**The triple:** of a workload with its bounds (`wlPureK`), from the machine's thread token, the slices and
the machine's share `nodeArmK sN cN w c addrsL epsL` (`DispatchDefs.lean`: the store's API server machine's
`sN`, the compactor's machine's `cN`), it does not panic. **`sN`, `cN` are parameters**, K10's and K11's
protocol shapes (the S1 start design), not designed yet.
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
abbrev NodeMain.spec (sN : Workload → w64 → List GoString → List GoString → IProp GF)
    (cN : w64 → List GoString → List GoString → IProp GF) : Prop :=
  ∀ [NetProtoGS] (w : Workload) (c : w64) (addrs eps : GoSlice) (addrsL epsL : List GoString),
  wlPureK w →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.dist ∗
      threadTok ∗ addrs ↦*□ addrsL ∗ eps ↦*□ epsL ∗ nodeArmK sN cN w c addrsL epsL }}
    (App (App (App (App (Val (@! dist.NodeMain)) (Val #w.val)) (Val #c)) (Val #addrs)) (Val #eps))
  {{ RET #(); True }}

end spec

end k8s_dist
end EtcdGrove
end Perennial
