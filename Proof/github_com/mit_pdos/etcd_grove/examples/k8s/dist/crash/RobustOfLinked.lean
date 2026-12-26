/- Lean-first (no Rocq counterpart).

# `k8s/dist`: `k8s_robust` from the two laws that are still open (proposal, 2026-12-25)

`k8s_robust_of`, the proof of `k8s_robust` (`Results.lean`), from the k8s side's boots over etcd-dist's crash cluster start at the lease mode `.none`
(`CrashBootLinked.lean`'s `k8s_robust_of_law`) and that start, `etcd_dist.clusterStartDCC_none`. `hhost` is `embed`'s `init()`; `hEM` is the branch of the
member's program that runs etcd's own main. Nobody has proved them, so this proves no deployment safe. A linking module.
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

/-- **`k8s_robust.spec` from the two open laws** (see the file header). -/
theorem k8s_robust_of (hhost : etcd_dist.distDefaultHost.law) (hEM : etcd_dist.Skel.distMainBranch.law) : k8s_robust.spec :=
  k8s_robust_of_law hhost (fun d Hd boot Hbf Henv Hfips Hmux _ _ Hrb =>
    -- (#99 gate (C)) the #99 premises, proved
    etcd_dist.clusterStartDCC_none d Hd boot Hbf Henv Hfips Hmux Hrb etcd_dist.Skel.corruptLinksAtD hhost hEM)

#print axioms k8s_robust_of

end k8s_dist
end EtcdGrove
end Perennial
