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

public import Proof.go_etcd_io.etcd.pkg.v3.netutil.HostLawLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.CrashBootLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.ClusterStartNoneLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DistCorruptLinksLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.EtcdMainArmLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.NoCrashTransfer

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

/-- **`k8s_robust`, over both of a member's arms** (see the file header; mainarm, 2026-12-28, plan piece J): each member runs
`MainLogger` or etcd's own `main` at random (`server.MainDeploymentLogger`); etcd's `main` is linked (`etcd_dist.Skel.Stage1.distMainArm_law_holds`,
a k8s cluster has no Maintenance client), and the one open law is `etcd_dist.etcd_safe_of_hostLaw`'s. `k8s_robust` is this theorem at the
law's proof. -/
theorem k8s_robust_of_hostLaw (hhost : netutil.GetDefaultHost.law) :
    k8s_robust.spec :=
  k8s_robust_of_law hhost (fun d Hd Hdisc boot Hbf Henv Hfips Hmux _ _ Hrb =>
    -- (#99 gate (C)) the #99 premises, proved
    etcd_dist.clusterStartDCC_none d Hd Hdisc boot Hbf Henv Hfips Hmux Hrb etcd_dist.Skel.corruptLinksAtD hhost
      etcd_dist.Skel.Stage1.distMainArm_law_holds)

#print axioms k8s_robust_of_hostLaw

/-- **`k8s_robust`** (mainarm, 2026-12-28): over both of a member's arms, `k8s_robust_of_hostLaw` at `netutil.GetDefaultHost.law_holds`. -/
theorem k8s_robust : k8s_robust.spec := k8s_robust_of_hostLaw netutil.GetDefaultHost.law_holds

#print axioms k8s_robust

section nocrash
open Robustness
attribute [local instance] etcdNetExts etcdNetExtsReal etcdNetExtsInterp etcdNetExtsReal_hasIdIssue
  etcdNetExtsReal_hasFs etcdNetExtsReal_hasNet etcdNetExtsReal_hasClock

/-- **The no-crash theorem from the crash one** (mainarm, 2026-12-28): a run with every machine stable is a run of `k8s_robust.spec`'s
crashing members (`RobustWithAssumption.all_stable`); `machines` is the members', the orchestrators' and the client machines'
(`machines_eq_split`). -/
theorem k8s_safe_nocrash_of_crash (h : k8s_robust.spec) : k8s_robust_nocrash.spec := by
  intro _ _ _ _ _ d boot Hbf Henv σs σo σn g Hσs Hσo Hσn HEnv Hbinlog Hfips Hmux
  rw [machines_eq_split]
  exact (h d boot Hbf Henv σs σo σn g Hσs Hσo Hσn HEnv Hbinlog Hfips Hmux).all_stable

/-- **`k8s_safe_nocrash` over both of a member's arms**: from `k8s_robust_of_hostLaw`, with no no-crash proof of etcd's own `main`
(`etcd_dist.server.distEtcdMainNC.law`; zeldovich, #102 8144704332). `k8s_safe_nocrash` is this theorem at the law's proof. -/
theorem k8s_safe_nocrash_of_hostLaw (hhost : netutil.GetDefaultHost.law) :
    k8s_robust_nocrash.spec :=
  k8s_safe_nocrash_of_crash (k8s_robust_of_hostLaw hhost)

#print axioms k8s_safe_nocrash_of_hostLaw

end nocrash

end k8s_dist
end EtcdGrove
end Perennial
