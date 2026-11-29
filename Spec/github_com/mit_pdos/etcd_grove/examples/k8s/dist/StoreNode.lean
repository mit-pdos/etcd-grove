/- Lean-first (no Rocq counterpart). **Draft** (K12 S4; proof in K12b, step S6).

`StoreNode(w, a, addrs, eps)` (`examples/k8s/dist/store.go`): the store workload's API server machine `a`.
**The triple:** of a store workload (`Workload.StoreOk`) and `a` below its API server count, from the
machine's thread token, the slices and the machine's share `sN w a addrsL epsL`, it does not panic (it never
returns once its store is made). **`sN` is a parameter**: K10's protocol shape (the late-bound store, the
S1 start design, `notes/k8s-dist-k12-scope.md` §3.2), not designed yet.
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
abbrev StoreNode.spec (sN : Workload → w64 → List GoString → List GoString → IProp GF) : Prop :=
  ∀ [NetProtoGS] (w : Workload) (a : w64) (addrs eps : GoSlice) (addrsL epsL : List GoString),
  w.StoreOk → 0 ≤ sint.Z a → sint.Z a < sint.Z w.apiservers →
  (addrsL.length : Int) = w.storeClients → epsL ≠ [] →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.dist ∗
      threadTok ∗ addrs ↦*□ addrsL ∗ eps ↦*□ epsL ∗ sN w a addrsL epsL }}
    (App (App (App (App (Val (@! dist.StoreNode)) (Val #w.val)) (Val #a)) (Val #addrs)) (Val #eps))
  {{ RET #(); True }}

end spec

end k8s_dist
end EtcdGrove
end Perennial
