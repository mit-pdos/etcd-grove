/- **The second arm at the members of a deployment with Maintenance or snapshot clients** (mainarm, 2026-12-28; plan piece J;
Lean-first). `distMainArmMaint.law` (`MaintClusterLinked.lean`) and `distMainArmSnap.law` (`MaintSnapshotClusterLinked.lean`) from the open
inputs of etcd's own `main` at those members' addresses (`distMainOpenMaint.law`, `distMainOpenSnap.law`), by `Skel.Stage1.etcdMainArm_of`
(`EtcdMainArmLinked.lean`), which holds at any address: `Stage1.EtcdMainOpen` there for a member without a health address, the arm whole
for one with (as `Skel.Stage1.distMainOpen.law` at the plain address). Linking tier. -/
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

/-- **The second arm's open inputs at the members of a deployment with Maintenance clients**: `Skel.Stage1.distMainOpen.law` at the
address `clusterStartDCC_maint` gives them. -/
abbrev distMainOpenMaint.law : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions],
      letI := etcdNetExtsCrashInterpD4b
      ∀ [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (input d : Deployment) (bl : List LogEntry) (c : ClusterNames) (i : Nat)
        (lm : lease.Mode) (kf : w64 → Option GName), d.WellFormed → leaseModeOk d lm → Robust.MemberDiskI.StartOk c d bl d.cfg.auth lm →
        ((d.members.getD i ⟨go!"", go!"", go!"", false, go!""⟩).health = go!"" →
          ∃ pub, Skel.Stage1.EtcdMainOpen c d bl i
            (withHealth d kf (maintAddrAt (GF := etcdDistGF) kf) c (d.members.getD i ⟨go!"", go!"", go!"", false, go!""⟩).client (d.ids.getD i (W64 0))) lm pub) ∧
        ((d.members.getD i ⟨go!"", go!"", go!"", false, go!""⟩).health ≠ go!"" →
          Nonempty (Robust.EtcdMainArm (Skel.Stage1.memberI c d bl i) c d (d.withClientPlan input) bl i
            (withHealth d kf (maintAddrAt (GF := etcdDistGF) kf) c (d.members.getD i ⟨go!"", go!"", go!"", false, go!""⟩).client (d.ids.getD i (W64 0)))))

theorem distMainArmMaint_law_of_open (hO : distMainOpenMaint.law) : distMainArmMaint.law := by
  intro _ _ _ _ G π input d bl c i lm kf Hd hcret hb Henv hlx hprefix hs Hfips
  obtain ⟨hno, hyes⟩ := hO input d bl c i lm kf Hd hlx hs
  by_cases hh : (d.members.getD i ⟨go!"", go!"", go!"", false, go!""⟩).health = go!""
  · obtain ⟨pub, hOp⟩ := hno hh
    exact ⟨Skel.Stage1.etcdMainArm_of c d bl i (d.withClientPlan input) _ Hd hcret hb Henv hlx hprefix hs Hfips pub hOp hh⟩
  · exact hyes hh

/-- **The second arm's open inputs at the members of a deployment with snapshot clients**: at the address
`clusterStartDCC_maint_snapshot` gives them. (Its members' snapshot readiness is `X04.backupAt`'s, where `Stage1.etcdMain_linked`'s rows
have `server.liveDfAt`: the laws must give the snapshot clients' address from these rows.) -/
abbrev distMainOpenSnap.law : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions],
      letI := etcdNetExtsCrashInterpD4b
      ∀ [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (input d : Deployment) (bl : List LogEntry) (c : ClusterNames) (i : Nat)
        (lm : lease.Mode) (kf : w64 → Option GName) (digest : List w8 → List w8), d.WellFormed → leaseModeOk d lm → Robust.MemberDiskI.StartOk c d bl d.cfg.auth lm →
        ((d.members.getD i ⟨go!"", go!"", go!"", false, go!""⟩).health = go!"" →
          ∃ pub, Skel.Stage1.EtcdMainOpen c d bl i
            (withHealth d kf (fun c a mid => snapshotAddrAt (G := G) kf c a mid digest) c (d.members.getD i ⟨go!"", go!"", go!"", false, go!""⟩).client (d.ids.getD i (W64 0))) lm pub) ∧
        ((d.members.getD i ⟨go!"", go!"", go!"", false, go!""⟩).health ≠ go!"" →
          Nonempty (Robust.EtcdMainArm (Skel.Stage1.memberI c d bl i) c d (d.withClientPlan input) bl i
            (withHealth d kf (fun c a mid => snapshotAddrAt (G := G) kf c a mid digest) c (d.members.getD i ⟨go!"", go!"", go!"", false, go!""⟩).client (d.ids.getD i (W64 0)))))

theorem distMainArmSnap_law_of_open (hO : distMainOpenSnap.law) : distMainArmSnap.law := by
  intro _ _ _ _ G π input d bl c i lm kf digest Hd hcret hb Henv hlx hprefix hs Hfips
  obtain ⟨hno, hyes⟩ := hO input d bl c i lm kf digest Hd hlx hs
  by_cases hh : (d.members.getD i ⟨go!"", go!"", go!"", false, go!""⟩).health = go!""
  · obtain ⟨pub, hOp⟩ := hno hh
    exact ⟨Skel.Stage1.etcdMainArm_of c d bl i (d.withClientPlan input) _ Hd hcret hb Henv hlx hprefix hs Hfips pub hOp hh⟩
  · exact hyes hh

end Perennial.EtcdGrove.etcd_dist

end
