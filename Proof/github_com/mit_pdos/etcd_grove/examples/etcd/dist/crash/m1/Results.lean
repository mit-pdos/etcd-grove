/- Distributed etcd crash safety, including authenticated workloads and revocable leases.

**On this branch `etcd_safe` is not proved, and this file does not build** (proposal, 2026-12-25). Its proof is `etcd_safe_of`, at two laws that nobody has
proved: `distDefaultHost.law` and `Skel.distMainBranch.law`. The names below for their proofs do not exist. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.EtcdSafeOfLinked

@[expose] public section

namespace Perennial.EtcdGrove.etcd_dist

/-- Optional routing only changes the stable machines. Each selected
    client still serves its slot in the same checked KV history. -/
theorem etcd_safe : etcd_robust.spec :=
  etcd_safe_of distDefaultHost_law_holds Skel.distMainBranch_law_holds

#print axioms etcd_safe

end Perennial.EtcdGrove.etcd_dist
