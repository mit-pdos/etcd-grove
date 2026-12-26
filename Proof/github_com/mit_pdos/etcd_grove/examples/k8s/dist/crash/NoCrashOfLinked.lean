/- Lean-first (no Rocq counterpart).

# `k8s/dist`: `k8s_safe_nocrash` from the crash proof and the two laws that are still open (proposal, 2026-12-26)

**A proposal, not approved: it changes the proof of a top-level theorem.** `k8s_safe_nocrash_of` proves `k8s_robust_nocrash.spec`, whose statement does not
change, from `k8s_robust_of` (`RobustOfLinked.lean`), at the executions in which every machine stays up. `hhost` is `embed`'s `init()`; `hEM` is the branch of the
member's program that runs etcd's own main. Nobody has proved them, so this proves no deployment safe. A linking module.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.crash.RobustOfLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.NoCrashTransfer

@[expose] public section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Robustness
attribute [local instance] etcdNetExts etcdNetExtsReal etcdNetExtsInterp etcdNetExtsReal_hasIdIssue
  etcdNetExtsReal_hasFs etcdNetExtsReal_hasNet etcdNetExtsReal_hasClock

/-- **The crash theorem gives the no-crash one**: the same machines in the same order, environment and bounds, with an empty list of machines that may crash. -/
theorem k8s_nocrash_of_crash (h : k8s_robust.spec) : k8s_robust_nocrash.spec := by
  intro _ _ _ _ _ d boot Hbf Henv σs σo σn g Hσs Hσo Hσn HEnv Hbinlog Hfips Hmux
  rw [machines_eq_split]
  exact (h d boot Hbf Henv σs σo σn g Hσs Hσo Hσn HEnv Hbinlog Hfips Hmux).all_stable

/-- **`k8s_robust_nocrash.spec` from the two open laws** (see the file header). -/
theorem k8s_safe_nocrash_of (hhost : etcd_dist.distDefaultHost.law) (hEM : etcd_dist.Skel.distMainBranch.law) : k8s_robust_nocrash.spec :=
  k8s_nocrash_of_crash (k8s_robust_of hhost hEM)

#print axioms k8s_safe_nocrash_of

end k8s_dist
end EtcdGrove
end Perennial
