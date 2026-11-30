/- Lean-first (no Rocq counterpart).

`d.Node(n)` (`examples/k8s/dist/deploy.go`): the deployment's `n`-th client machine, its workload's index
`j` and its index `c` among the workload's client machines, or `ok = false` if there is none. **The
triple:** the result is `Deployment.nodeOf` (`DispatchDefs.lean`) of the deployment `d` the value `v`
holds (its two workloads: `NodeCount` of each). K12 S4, a callee of `NodeDeployment`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.DispatchDefs

@[expose] public section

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
abbrev Deployment.Node.spec : Prop :=
  ∀ (v : dist.Deployment) (d : Deployment) (n : w64),
  v.StoreW' = d.storeW.val → v.CompW' = d.compW.val →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.dist }}
    (App (Val #(methods dist.Deployment.ty go!"Node" #v)) (Val #n))
  {{ (j c : w64) (ok : Bool), RET (PairV (PairV #j #c) #ok);
      ⌜if ok then d.nodeOf n = some (j, c) else d.nodeOf n = none⌝ }}

end spec

end k8s_dist
end EtcdGrove
end Perennial
