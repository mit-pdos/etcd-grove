/- Lean-first (no Rocq counterpart).

#92 stage 1's results, as tcb roots (`etc/tcb-collections/etcd-robust-stage1.txt`), so that `etc/tcb-report.py`
sees them and names what they rest on:

- `etcdBootCOff_realOf` (`ThmARealBootLinked.lean`): theorem A closed over the real member, over X04's open holes
  (`Stage1.Holes`, one hypothesis: hypotheses are not axioms, so the collection lists none of them).
- `etcdBootCOff_real` (`FreshLawGuardedLinked.lean`) proves the same conclusion for the deployed member with both startup paths.

Each is restated with its own statement (`type_of%`), under `Skel.Results`. A linking module.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FreshLawGuardedLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.ThmARealBootLinked

@[expose] public section

namespace Perennial.EtcdGrove.etcd_dist.Skel.Results

/-- Stage 1: theorem A closed over the real member, over X04's open holes. -/
theorem etcdBootCOff_realOf : type_of% @Skel.etcdBootCOff_realOf := @Skel.etcdBootCOff_realOf

/-- Stage 1 boot for the deployed member, with both startup paths supplied. -/
theorem etcdBootCOff_real : type_of% @Skel.etcdBootCOff_real := @Skel.etcdBootCOff_real

end Perennial.EtcdGrove.etcd_dist.Skel.Results

end

#print axioms Perennial.EtcdGrove.etcd_dist.Skel.Results.etcdBootCOff_realOf

#print axioms Perennial.EtcdGrove.etcd_dist.Skel.Results.etcdBootCOff_real
