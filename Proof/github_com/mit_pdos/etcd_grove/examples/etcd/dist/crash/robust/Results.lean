/-
The robust scaffold's (#92) results, as tcb roots, so that `etc/tcb-report.py` sees them and the
`sorry`s they rest on are named (`etc/tcb-collections/robust-scaffold.txt`), not hidden:

- `etcdBootCOff_R`: theorem A over the facade `MemberDiskI` (`ThmA.lean`; no `sorry`);
- `etcdBootCOff_viaSlot`: theorem A's statement word for word, through today's slot (`SlotRealize.lean`);
- `etcdBootOnly_R`, `etcdBootOnly_viaSlot`: M3's boot-only theorems (`bootonly/BootOnlyRobust.lean`);
- `I_slot_laws`: today's slot realizes the facade's laws;
- `I_comp_laws`: the component realization's laws (`CompLaws.lean`), over the named restart and crash laws
  (M5 obligations) and resting on CompLaws' `sorry`s (`I_comp_boot_fresh`, and `I_comp_crash`'s four parked haves):
  `SCAFFOLD.md`;
- `I_comp_lawsPK` (M5): `I_comp_laws` at `P := compPK`, with `newServerR.law`, `newServerF.law` and `memBootFK.law`
  discharged by `RestartGlue.lean`'s glues over `specCaseComp (compK …)`, `bootRestartK.law`/`bootFirstK.law` and
  `compSWAlloc.law`, at theorem A's deployment facts;
- `I_comp_lawsPK1` (M5 W1, `CompPKLinked.lean`): `I_comp_lawsPK` at the member's WAL area `compWalAOf`, with
  `compWalA_first.law`, `compWalA_crash.law`, raft's crash law and the boot log's marshalling discharged;
- `etcdBootCOff_comp` (M5 W5, `CompThmALinked.lean`): theorem A over the component realization at the member custody,
  over the laws still undischarged there (`CompPKLaws`). A tracked root, not a top-level statement.

Each is restated with its own statement (`type_of%`), under `Robust.Results`. A linking module.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.ThmA
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.SlotRealize
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompLaws
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.RestartGlue
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompPKLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompThmALinked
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

/-- The component realization's laws (rests on CompLaws' `sorry`s). -/
theorem I_comp_laws : type_of% @Robust.I_comp_laws := @Robust.I_comp_laws

/-- M5: the component realization's laws at `P := compPK`, the glues applied. -/
theorem I_comp_lawsPK : type_of% @Robust.I_comp_lawsPK := @Robust.I_comp_lawsPK

/-- M5 W1: `I_comp_lawsPK` at the member's WAL area, four more laws discharged. -/
theorem I_comp_lawsPK1 : type_of% @Robust.I_comp_lawsPK1 := @Robust.I_comp_lawsPK1

/-- M5 W5: theorem A over the component realization at the member custody, over `CompPKLaws` (not top-level). -/
theorem etcdBootCOff_comp : type_of% @Robust.etcdBootCOff_comp := @Robust.etcdBootCOff_comp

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
#print axioms Perennial.EtcdGrove.etcd_dist.Robust.Results.I_comp_lawsPK
#print axioms Perennial.EtcdGrove.etcd_dist.Robust.Results.I_comp_lawsPK1
#print axioms Perennial.EtcdGrove.etcd_dist.Robust.Results.etcdBootCOff_comp
