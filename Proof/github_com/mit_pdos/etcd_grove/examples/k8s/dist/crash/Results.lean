/- Lean-first (no Rocq counterpart).

# `k8s/dist`: `k8s_robust` (#92; Frans's statement, approved 2026-12-15, 7735224051)

The distributed Kubernetes deployment's crash theorem, `k8s_robust.spec` (`Spec/.../k8s/dist/TopLevelRobustness.lean`:
the etcd members crash and restart, the orchestrators and client machines never crash), from the k8s side's boots over
etcd-dist's crash cluster start at the lease mode `.none` (`CrashBootLinked.lean`'s `k8s_robust_of_law`) and that start,
`etcd_dist.clusterStartDCC_none` (`etcd/dist/crash/m1/ClusterStartNoneLinked.lean`). Its own module (a root of
`etc/proof_roots.py`, collection `etc/tcb-collections/k8s-robust.txt`), apart from `k8s_safe_nocrash`'s
(`../TopLevelRobustness.lean`, collection `k8s-dist.txt`), as `etcd_safe` is apart from `etcd_safe_nocrash`.

**On this branch `k8s_robust` is not proved, and this file does not build** (proposal, 2026-12-25). Its proof is `k8s_robust_of` (`RobustOfLinked.lean`), at two
laws that nobody has proved: `distDefaultHost.law` and `Skel.distMainBranch.law`. The names below for their proofs do not exist.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.crash.RobustOfLinked

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

/-- **`k8s_robust`** (see the file header). -/
theorem k8s_robust : k8s_robust.spec :=
  k8s_robust_of etcd_dist.distDefaultHost_law_holds etcd_dist.Skel.distMainBranch_law_holds

#print axioms k8s_robust

end k8s_dist
end EtcdGrove
end Perennial
