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
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.EtcdMainArmLinked

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

/-- **`k8s_robust`, over both of a member's arms** (see the file header; mainarm, 2026-12-28, plan piece J): each member runs
`MainLogger` or etcd's own `main` at random (`server.MainDeploymentLogger`), so the cluster start takes the two open laws
`etcd_dist.etcd_safe_of_mainLaws` takes for a deployment without Maintenance clients (a k8s cluster has none). `k8s_robust` is
this theorem once they are proved. -/
theorem k8s_robust_of_mainLaws (hhost : netutil.GetDefaultHost.law) (hMO : etcd_dist.Skel.Stage1.distMainOpen.law) :
    k8s_robust.spec :=
  k8s_robust_of_law hhost (fun d Hd boot Hbf Henv Hfips Hmux _ _ Hrb =>
    -- (#99 gate (C)) the #99 premises, proved
    etcd_dist.clusterStartDCC_none d Hd boot Hbf Henv Hfips Hmux Hrb etcd_dist.Skel.corruptLinksAtD hhost
      (etcd_dist.Skel.Stage1.distMainArm_law_of_open hMO))

#print axioms k8s_robust_of_mainLaws

end k8s_dist
end EtcdGrove
end Perennial
