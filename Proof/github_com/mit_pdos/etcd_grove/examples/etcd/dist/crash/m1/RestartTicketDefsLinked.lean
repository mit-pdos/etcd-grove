/- The selected writer and its directory receipt are shared by the restart
   opener and the live snapshot protocol. Neither proof depends on the other. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornDefragSupply
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornExchange
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornSelRt
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartHypsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartIdentityLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartLawsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartRowsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Restart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StopImage
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.KSwalk
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartCalleesLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartWalLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartOpenLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.NewServerImageLaw4
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartDataLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberCrashBoot
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRaftNode
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.NewServerImageLaw4Sel
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MemberTicketLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartSnapshotLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RealRowsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.NewServerImageLaw4SelLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RestartNodeSelLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartBackendSelLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CorruptLaws

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3

namespace etcd_dist
namespace Skel

section holdsBRtWired
open Perennial.EtcdGrove.Robust (atCtxD)
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
variable [bbolt_sem : go_etcd_io.bbolt.Assumptions]
variable [zap_sem : go_uber_org.zap.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go.BasicIntoValInj] [HasExt idIssueExt] [HasExt reflectExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- The writer selected by the boot transaction is the writer of the release gate.
Keep that name available until the running server has installed its snapshot row. -/
def selectedRestartActiveAt (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (γd γf : GName) (WLb : Nat → IProp GF)
    (γB : BNames) (i : Fs.Ino) (a : w64) (γ : ApplyNames) (ρ : GName) (key : Option GName := none) : IProp GF :=
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  iprop((∃ (g : DataGB) (u : Nat) (r : GName × Fs.Ino × Option Nat × GName),
    ⌜gnAtB g γf ∧ r.2.1 = i ∧ u ≤ uint.nat a⌝ ∗ dataStoreB c img eqD L g γd γf WLb (defrag := key) ∗
    ghostVar g.γv (1 : Qp).half (BornPh.running none none u r false (some ρ) key) ∗
    selectedRestartWriterB c g.γb r γB ρ γ ∗ runMoveCellB L r.1 r.2.1 γB) ∗ bornMember c L γd)

/-- Selected restart writer ticket bundle (twin of `selectedQd` using `selectedRestartActive`). -/
def selectedRestartQd (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (WLb : GooseLocalGS GF → GName → Nat → IProp GF)
    (L : GooseLocalGS GF) (rd : Bool) (ρ : GName) (γA : ApplyNames) (γd γf : GName) (γB : BNames)
    (i0 : Fs.Ino) (Dn : backend.Data) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iprop(selectedRestartActiveAt c img eqD L γd γf (WLb L γf) γB i0 (metaIdx Dn) γA ρ ∗
    ⌜γA.rd = rd⌝ ∗ floorNz γf ∗
    (∃ g : DataGB, ⌜gnAtB g γf⌝ ∗ bootClosed g.γb) ∗
    monoNatLbOwn γf (uint.nat (metaIdx Dn)) ∗
    snapDirInvL (config.snapDirOf c.dd) c.γsd (img L) (rmTB γf (WLb L γf)))

def selectedRestartQdDf (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (WLb : GooseLocalGS GF → GName → Nat → IProp GF)
    (L : GooseLocalGS GF) (rd : Bool) (ρ : GName) (γA : ApplyNames) (γd γf : GName) (γB : BNames)
    (i0 : Fs.Ino) (Dn : backend.Data) : IProp GF :=
  iprop(bootDf L γf c.dd ∗ selectedRestartQd c img eqD WLb L rd ρ γA γd γf γB i0 Dn)

end holdsBRtWired

section memberRtWired
open Iris.ProgramLogic Robustness Net etcdstart github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage)
open Perennial.EtcdGrove.Skel.Model (MOk WOk recover)

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04
open WalKeepR
variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)

/-- Member-level `selectedRestartQd` bundle. -/
abbrev memberSelectedRestartQd (a : Inputs) (L : GooseLocalGS etcdDistGF) :
    GName → ApplyNames → GName → GName → backend.BNames → Fs.Ino → backend.Data → IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  selectedRestartQd (memberDataNU c d bl i) (image c d bl) sameImage
    (codeLbStar c d i (pinInputs a)) L true

abbrev memberSelectedRestartQdDf (a : Inputs) (L : GooseLocalGS etcdDistGF) :
    GName → ApplyNames → GName → GName → backend.BNames → Fs.Ino → backend.Data → IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  selectedRestartQdDf (memberDataNU c d bl i) (image c d bl) sameImage
    (codeLbStar c d i (pinInputs a)) L true

end X04
end memberRtWired

end Skel
end etcd_dist
end EtcdGrove
end Perennial
