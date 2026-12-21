/- Lean-first (no Rocq counterpart).

# `k8s/dist`: `k8s_robust` (#92; Frans's statement, approved 2026-12-15, 7735224051)

The distributed Kubernetes deployment's crash theorem, `k8s_robust.spec` (`Spec/.../k8s/dist/TopLevelRobustness.lean`:
the etcd members crash and restart, the orchestrators and client machines never crash), from the k8s side's boots over
etcd-dist's crash cluster start at the lease mode `.none` (`CrashBootLinked.lean`'s `k8s_robust_of_law`) and that start,
`etcd_dist.clusterStartDCC_none` (`etcd/dist/crash/m1/ClusterStartNoneLinked.lean`). Its own module (a root of
`etc/proof_roots.py`, collection `etc/tcb-collections/k8s-robust.txt`), apart from `k8s_safe_nocrash`'s
(`../TopLevelRobustness.lean`, collection `k8s-dist.txt`), as `etcd_safe` is apart from `etcd_safe_nocrash`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.CrashBootLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.ClusterStartNoneLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DistCorruptLinksLinked

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

/-- **`k8s_robust`** (see the file header). -/
theorem k8s_robust : k8s_robust.spec :=
  k8s_robust_of_law (fun d Hd boot Hbf Henv Hfips Hmux _ _ Hrb =>
    -- (#99 gate (C)) the #99 premises, proved
    etcd_dist.clusterStartDCC_none d Hd boot Hbf Henv Hfips Hmux Hrb etcd_dist.Skel.corruptLinksAtD)

#print axioms k8s_robust

end k8s_dist
end EtcdGrove
end Perennial
