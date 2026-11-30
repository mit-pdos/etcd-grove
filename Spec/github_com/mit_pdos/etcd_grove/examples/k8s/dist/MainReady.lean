/- Lean-first (no Rocq counterpart).

`MainReady(w, eps, addrs, obs)` (`examples/k8s/dist/dist.go`): workload `w`'s orchestrator (K12 S4).
**The triple:** of a workload with its bounds (`wlPureK`), the members' plain endpoints, the machine's pure
facts (`orchMachinePureK`), from the machine's thread token, the slices, an observer whose hooks run
(`storeObsOk`) and the workload's orchestrator share `wlShareK cO w epsL addrsL` (`DispatchDefs.lean`: the
cluster for `AwaitCluster`'s read, then the store's `RunStore` precondition or the compactor's `cO`), it
returns (post `True`). **`cO` is a parameter**, K11's protocol shape (the S1 start design), not designed yet.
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
abbrev MainReady.spec (cO : List GoString → IProp GF) : Prop :=
  ∀ [NetProtoGS] (w : Workload) (eps addrs : GoSlice) (epsL addrsL : List GoString) (obs : dist.Observer),
  wlPureK w → plainEndpoints epsL → orchMachinePureK (GF := GF) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.dist ∗
      threadTok ∗ eps ↦*□ epsL ∗ addrs ↦*□ addrsL ∗ storeObsOk obs ∗ wlShareK cO w epsL addrsL }}
    (App (App (App (App (Val (@! dist.MainReady)) (Val #w.val)) (Val #eps)) (Val #addrs)) (Val #obs))
  {{ (r : dist.Result), RET #r; True }}

end spec

end k8s_dist
end EtcdGrove
end Perennial
