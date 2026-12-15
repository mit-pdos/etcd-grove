/- I-S, I-L. Instantiate the ordinary batch at the same ticket, hook
and timer row used by snapshot replacement. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeasePrimaryPinnedLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterPinnedModeLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterPinnedRmLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterTimerReturnLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterApplyCrLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterHookBatchLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterHookKit
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterHookSnap

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3

section memberPin
open Iris.ProgramLogic Robustness Net etcdstart github_com.mit_pdos.etcd_grove.examples.etcd.dist

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04
open WalKeepR
variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)

theorem memberPinned_batchFresh (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (γw γd γf : GName) (δ : ApplyNames) (p : GName) (s : Loc) (k0 : Nat)
    (γil g lw : GName) (r : Option Nat) (IrB : BNames → IProp etcdDistGF)
    (QB : BNames → w64 → IProp etcdDistGF)
    (hQ : ∀ γ, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ QB γ a ==∗ QB γ b)) :
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let M := (memberPinnedSeam c d bl i π a L γw γd γf δ p).modeAt s k0
    EtcdServer.applyAll.specBatch (GF := etcdDistGF) (hG := hG) (some M) (selCrLink γil)
      (fun γr _ ls => savedWriterPr.P γr γr.raft.raft.boot.length ls)
      (some (1 : Qp).half.half) (ciSavedFreshAt g lw) (freshCITriple lw)
      (hookWithNames δ (crHookAt (freshCITriple lw) (1 : Qp).half.half))
      (TMsc := fun cl => freshClaimRow cl r lw IrB QB)
      (be := (SnapshotRow.guarded p backend.backend.wp_Snapshot).be)
      (Chan := fun γ w => { srvApi.srvChan γ w with loan := true }) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro M
  exact wp_batch_withNames δ (EtcdServer.wp_batchCrFresh γil g lw (some (1 : Qp).half.half)
    r IrB QB M (memberPinned_mono c d bl i π a L γw γd γf δ p s k0)
    (memberPinned_rmT c d bl i π a L γw γd γf δ p s k0 _) hQ
    (SnapshotRow.guarded p backend.backend.wp_Snapshot)
    (memberPinned_primaryLaw c d bl i π a L γw γd γf δ p s k0))

theorem memberPinned_batchRestart (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (γw γd γf : GName) (δ : ApplyNames) (p : GName) (s : Loc) (k0 : Nat)
    (γil g lw : GName) (r : Option Nat) (IrB : BNames → IProp etcdDistGF)
    (QB : BNames → w64 → IProp etcdDistGF)
    (hQ : ∀ γ, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ QB γ a ==∗ QB γ b)) :
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let M := (memberPinnedSeam c d bl i π a L γw γd γf δ p).modeAt s k0
    EtcdServer.applyAll.specBatch (GF := etcdDistGF) (hG := hG) (some M) (selCrLink γil)
      (fun γr _ ls => savedWriterPr.P γr γr.raft.raft.boot.length ls)
      (some (1 : Qp).half.half) (ciSavedAt g) srvCITriple
      (hookWithNames δ (crHookAt srvCITriple (1 : Qp).half.half))
      (TMsc := fun cl => rtClaimRow cl r lw IrB QB)
      (be := (SnapshotRow.guarded p backend.backend.wp_Snapshot).be)
      (Chan := fun γ w => { srvApi.srvChan γ w with loan := true }) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro M
  exact wp_batch_withNames δ (EtcdServer.wp_batchCrRestart γil g lw (some (1 : Qp).half.half)
    r IrB QB M (memberPinned_mono c d bl i π a L γw γd γf δ p s k0)
    (memberPinned_rmT c d bl i π a L γw γd γf δ p s k0 _) hQ
    (SnapshotRow.guarded p backend.backend.wp_Snapshot)
    (memberPinned_primaryLaw c d bl i π a L γw γd γf δ p s k0))

end X04
end memberPin
end Perennial.EtcdGrove.etcd_dist.Skel
