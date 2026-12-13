/- Lean-first (no Rocq counterpart).

#92 stage 1's results, as tcb roots (`etc/tcb-collections/etcd-robust-stage1.txt`), so that `etc/tcb-report.py`
sees them and names what they rest on:

- `etcdBootCOff_realOf` (`ThmARealLinked.lean`): theorem A closed over the real member, over X04's open holes
  (`Stage1.Holes`, one hypothesis: hypotheses are not axioms, so the collection lists none of them). The final
  landing adds `etcdBootCOff_real`, the same conclusion with the holes proved, here.

Each is restated with its own statement (`type_of%`), under `Skel.Results`. A linking module.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.ThmARealLinked

@[expose] public section

namespace Perennial.EtcdGrove.etcd_dist.Skel.Results

/-- Stage 1: theorem A closed over the real member, over X04's open holes. -/
theorem etcdBootCOff_realOf : type_of% @Skel.etcdBootCOff_realOf := @Skel.etcdBootCOff_realOf

end Perennial.EtcdGrove.etcd_dist.Skel.Results

end

#print axioms Perennial.EtcdGrove.etcd_dist.Skel.Results.etcdBootCOff_realOf
