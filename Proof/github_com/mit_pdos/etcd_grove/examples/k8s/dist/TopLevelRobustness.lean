/- Lean-first (no Rocq counterpart).

# `k8s/dist`: `k8s_safe_nocrash` (K12, `notes/k8s-dist-k12-scope.md`)

The distributed Kubernetes deployment's no-crash theorem, `k8s_robust_nocrash.spec`
(`Spec/.../k8s/dist/TopLevelRobustness.lean`), from the crash proof (`crash/NoCrashOfLinked.lean`). **A proposal, not approved** (2026-12-26): until then it had a
proof with no crash, whose members' boot covers no branch that runs etcd's own main.

**On this branch `k8s_safe_nocrash` is not proved, and this file does not build.** Its proof is `k8s_safe_nocrash_of`, at two laws that nobody has proved:
`distDefaultHost.law` and `Skel.distMainBranch.law`. The names below for their proofs do not exist.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.TopLevelRobustness
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.crash.NoCrashOfLinked

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

/-- **`k8s_safe_nocrash`** (see the file header). -/
theorem k8s_safe_nocrash : k8s_robust_nocrash.spec :=
  k8s_safe_nocrash_of etcd_dist.distDefaultHost_law_holds etcd_dist.Skel.distMainBranch_law_holds

#print axioms k8s_safe_nocrash

end k8s_dist
end EtcdGrove
end Perennial
