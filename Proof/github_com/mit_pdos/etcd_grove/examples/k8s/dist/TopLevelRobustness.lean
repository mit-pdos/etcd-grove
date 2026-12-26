/- Lean-first (no Rocq counterpart).

# `k8s/dist`: `k8s_safe_nocrash` (K12, `notes/k8s-dist-k12-scope.md`)

The distributed Kubernetes deployment's no-crash theorem, `k8s_robust_nocrash.spec`
(`Spec/.../k8s/dist/TopLevelRobustness.lean`), from the skeleton (`BootSkel.lean`'s `k8s_safe_nocrash_of_boot`),
the malformed deployments' boots (`BootBadNCLinked.lean`: `k8sBootNCBad_holds`, through
`k8s_safe_nocrash_of_bootWF`) and the well-formed deployments' boots (`BootNCLinked.lean`: `k8sBootNC_holds`, from
the start `k8s_startG` and the machines' linked entry points, `DispatchLinked.lean`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.TopLevelRobustness
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.BootNCLinked

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

/-- **`k8s_safe_nocrash`** (see the file header). -/
theorem k8s_safe_nocrash : k8s_robust_nocrash.spec :=
  k8s_safe_nocrash_of_bootWF k8sBootNC_holds

#print axioms k8s_safe_nocrash

end k8s_dist
end EtcdGrove
end Perennial
