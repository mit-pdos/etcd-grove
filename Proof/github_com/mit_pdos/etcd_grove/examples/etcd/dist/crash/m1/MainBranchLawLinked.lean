/- Lean-first (no Rocq counterpart).

**The etcd-main branch at the crash theorems' member, as one hypothesis** (proposal, 2026-12-25; the Go is `p2-realmain`'s, not landed).

* `Stage1.mainAddrOk`: the three classes of member address of the crash theorems, with the KV floor of each.
* `distMainBranch.law`: at every member of these classes, `mainBranch.holds` (`robust/MainBranch.lean`).

The crash theorems at `Stage1.realRGuarded` take the law. It cannot be proved here: `etcdmain.Main` at this member is above them in the imports
(`EtcdMainLinked.lean`). `MainBranchHoldsLinked.lean`, above both, proves it from three laws that nobody has proved, so no deployment theorem follows yet.

Linking tier (`realRGuarded` is in a linking module).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.MainBranch
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MemberGuardedLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeaseBootCfgLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaintSnapshotAddrLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SnapshotHashFactoryLinked

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

/-- **Member `i`'s KV floor `g` and address facts `Addr`, in the crash theorems**: no maintenance client; one, with auth off; or a backup client, with auth off and
one voter (`clusterStartDCC_none` and `etcdBootCMode_of_serve`; `clusterStartDCC_maint`; `clusterStartDCC_maint_snapshot`). -/
abbrev Stage1.mainAddrOk [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (c : ClusterNames) (d : Deployment) (i : Nat) (g : Option GName)
    (Addr : IProp etcdDistGF) : Prop :=
  (g = none ∧ Addr = memberAddrD c d i) ∨
  (d.cfg.auth = false ∧ ∃ kf : w64 → Option GName, g = kf (memberIdD d i) ∧
    Addr = withHealth d kf (maintAddrAt (GF := etcdDistGF) (G := G) kf) c (d.members.getD i ⟨go!"", go!"", go!"", false, go!""⟩).client (memberIdD d i)) ∨
  (d.cfg.auth = false ∧ backend.SnapshotPipe.eligible c.γ ∧
    ∃ (kf : w64 → Option GName) (digest : List w8 → List w8) (hashState : GooseLocalGS etcdDistGF → GoInterfaceOk → List w8 → IProp etcdDistGF),
      (∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; backend.SnapshotPipe.hashFactory (hashState L) digest) ∧
      (∀ bs, (digest bs).length = 32) ∧ g = kf (memberIdD d i) ∧
      Addr = withHealth d kf (fun c a mid => snapshotAddrAt (GF := etcdDistGF) (G := G) kf c a mid digest) c
        (d.members.getD i ⟨go!"", go!"", go!"", false, go!""⟩).client (memberIdD d i))

/-- **`mainBranch.holds` at the crash theorems' member** (see the file header), from what those theorems know of the member's cluster before it starts. -/
abbrev distMainBranch.law : Prop :=
  ∀ [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
    [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
    [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS] (input d : Deployment) (c : ClusterNames) (bl : List LogEntry) (i : Nat) (m : Member)
    (lm : lease.Mode) (g : Option GName) (Addr : IProp etcdDistGF),
    d.WellFormed → d.members[i]? = some m → c.γk.cret = cretOf d → receiptBound etcdDistGF ≤ etcdSteps → EtcdEnv d → leaseModeOk d lm →
    (c.γk.lm = .revocable → idPfxOf (W16 (uint.Z (memberIdD d i))) ∈ c.γk.gps) → Robust.MemberDiskI.StartOk c d bl d.cfg.auth lm →
    crypto.fips140.GodebugFips140Off → net.http.godebugHttpmuxgo121 ≠ go!"1" →
    Stage1.mainAddrOk c d i g Addr →
    mainBranch.holds input (ImgR.IB (Stage1.realRGuarded (G := G) d π bl c i)) c d bl i lm g Addr

end Perennial.EtcdGrove.etcd_dist.Skel
end
