/- **The second arm at the members of a deployment with Maintenance clients** (mainarm, 2026-12-28; plan piece J; Lean-first).
`distMainArmMaint.law` (`MaintClusterLinked.lean`) by `Skel.Stage1.etcdMainArm_of` (`EtcdMainArmLinked.lean`). Linking tier. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.EtcdMainArmLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MaintSnapshotClusterLinked

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk GooseGlobalGS.gooseInvGS

/-- **`distMainArmMaint.law`**: `Skel.Stage1.etcdMainArm_of` at each member, at its KV floor `kf mid` and the table of `maintAddrAt`
(`Skel.Stage1.servedAs_maint`, `Skel.Stage1.addr_maint`). -/
theorem distMainArmMaint_law_holds : distMainArmMaint.law := by
  intro _ _ _ _ G π input d bl c i lm kf Hd ha hcret hb Henv hlx hprefix hs Hfips Hmux
  exact ⟨Skel.Stage1.etcdMainArm_of c d bl i (d.withClientPlan input) _ ⟨Hd, hcret, hb, Henv, hlx, hprefix, hs, Hfips, Hmux⟩
    (kf (memberIdD d i)) false (Skel.Stage1.maintSvc c d i kf)
    (fun L ht => Skel.Stage1.servedAs_maint c d bl i Henv hs L ht (by unfold etcdSteps at hb; omega) ha kf)
    (Skel.Stage1.addr_maint c d i kf)⟩

/-- The same voter serves Snapshot and the writer calls after either startup. -/
theorem distMainArmSnap_law_holds : distMainArmSnap.law := by
  intro _ _ _ _ G π input d bl c i lm kf digest hashState Hd ha hcret hb Henv hlx hprefix hs Hfips Hmux h hNew hdigest
  exact ⟨Skel.Stage1.etcdMainArm_of c d bl i (d.withClientPlan input) _ ⟨Hd, hcret, hb, Henv, hlx, hprefix, hs, Hfips, Hmux⟩
    (kf (memberIdD d i)) true (snapshotSvc kf c (memberIdD d i) digest)
    (fun L ht => Skel.Stage1.servedAs_snapshot c d bl i Henv hs L ht (by unfold etcdSteps at hb; omega)
      ha kf h digest (hashState L) (hNew L) hdigest)
    (Skel.Stage1.addr_snapshot c d i kf digest)⟩

end Perennial.EtcdGrove.etcd_dist

end
