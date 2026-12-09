/-
The robust scaffold's (#92) results, as tcb roots, so that `etc/tcb-report.py` sees them and the
`sorry`s they rest on are named (`etc/tcb-collections/robust-scaffold.txt`), not hidden:

- `etcdBootCOff_R`: theorem A over the facade `MemberDiskI` (`ThmA.lean`; no `sorry`);
- `etcdBootCOff_viaSlot`: theorem A's statement word for word, through today's slot (`SlotRealize.lean`);
- `etcdBootOnly_R`, `etcdBootOnly_viaSlot`: M3's boot-only theorems (`bootonly/BootOnlyRobust.lean`);
- `I_slot_laws`: today's slot realizes the facade's laws;
- `I_comp_laws`: the component realization's laws (`CompLaws.lean`), over the named restart and crash laws
  (M5 obligations) and resting on CompLaws' five `sorry`s (`I_comp_first`, `I_comp_boot_fresh`,
  `I_comp_crash`, `I_comp_restCrash`, `I_comp_newServer_fresh`): `SCAFFOLD.md`.

Each is restated with its own statement (`type_of%`), under `Robust.Results`. A linking module.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.ThmA
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.SlotRealize
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompLaws
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.bootonly.BootOnlyRobust

@[expose] public section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust
namespace Results

/-- Theorem A over the facade. -/
theorem etcdBootCOff_R : type_of% @etcd_dist.etcdBootCOff_R := @etcd_dist.etcdBootCOff_R

/-- Theorem A's statement word for word, through today's slot. -/
theorem etcdBootCOff_viaSlot : type_of% @Robust.etcdBootCOff_viaSlot := @Robust.etcdBootCOff_viaSlot

/-- M3: the boot-only theorem over the facade. -/
theorem etcdBootOnly_R : type_of% @etcd_dist.etcdBootOnly_R := @etcd_dist.etcdBootOnly_R

/-- M3: the boot-only theorem through today's slot. -/
theorem etcdBootOnly_viaSlot : type_of% @Robust.etcdBootOnly_viaSlot := @Robust.etcdBootOnly_viaSlot

/-- Today's slot realizes the facade's laws. -/
theorem I_slot_laws : type_of% @Robust.I_slot_laws := @Robust.I_slot_laws

/-- The component realization's laws (rests on CompLaws' five `sorry`s). -/
theorem I_comp_laws : type_of% @Robust.I_comp_laws := @Robust.I_comp_laws

end Results
end Robust
end etcd_dist
end EtcdGrove
end Perennial

end

#print axioms Perennial.EtcdGrove.etcd_dist.Robust.Results.etcdBootCOff_R
#print axioms Perennial.EtcdGrove.etcd_dist.Robust.Results.etcdBootCOff_viaSlot
#print axioms Perennial.EtcdGrove.etcd_dist.Robust.Results.etcdBootOnly_R
#print axioms Perennial.EtcdGrove.etcd_dist.Robust.Results.etcdBootOnly_viaSlot
#print axioms Perennial.EtcdGrove.etcd_dist.Robust.Results.I_slot_laws
#print axioms Perennial.EtcdGrove.etcd_dist.Robust.Results.I_comp_laws
