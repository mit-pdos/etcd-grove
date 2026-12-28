/-
The robust scaffold's (#92) results, as tcb roots, so that `etc/tcb-report.py` sees them
(`etc/tcb-collections/robust-scaffold.txt`):

- `etcdBootCOff_R`: theorem A over the facade `MemberDiskI` (`ThmA.lean`; no `sorry`);
- `etcdBootOnly_R`, `etcdBootOnly_viaSlot`: M3's boot-only theorems (`bootonly/BootOnlyRobust.lean`);
- `I_slot_laws`: today's slot realizes the facade's laws.

Each is restated with its own statement (`type_of%`), under `Robust.Results`. A linking module.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.ThmA
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.SlotRealize
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompLaws
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.RestartGlue
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.bootonly.BootOnlyRobust

@[expose] public section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust
namespace Results

/-- Theorem A over the facade. -/
theorem etcdBootCOff_R : type_of% @etcd_dist.etcdBootCOff_R := @etcd_dist.etcdBootCOff_R

/-- M3: the boot-only theorem over the facade. -/
theorem etcdBootOnly_R : type_of% @etcd_dist.etcdBootOnly_R := @etcd_dist.etcdBootOnly_R

/-- M3: the boot-only theorem through today's slot. -/
theorem etcdBootOnly_viaSlot : type_of% @Robust.etcdBootOnly_viaSlot := @Robust.etcdBootOnly_viaSlot

/-- Today's slot realizes the facade's laws. -/
theorem I_slot_laws : type_of% @Robust.I_slot_laws := @Robust.I_slot_laws

end Results
end Robust
end etcd_dist
end EtcdGrove
end Perennial

end

#print axioms Perennial.EtcdGrove.etcd_dist.Robust.Results.etcdBootCOff_R
#print axioms Perennial.EtcdGrove.etcd_dist.Robust.Results.etcdBootOnly_R
#print axioms Perennial.EtcdGrove.etcd_dist.Robust.Results.etcdBootOnly_viaSlot
#print axioms Perennial.EtcdGrove.etcd_dist.Robust.Results.I_slot_laws
