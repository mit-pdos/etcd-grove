/- The fresh batch keeps the publication guard when the writer freezes
the backend for a snapshot. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeasePrimaryPinnedLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterPinnedBatchLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterSnapshotName

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.cindex
  _root_.Perennial.EtcdGrove.go_etcd_io.etcd.server.v3.storage go_etcd_io.etcd.server.v3.etcdserver
  _root_.Perennial.EtcdGrove.go_etcd_io.etcd.server.v3 _root_.Perennial.go_etcd_io.etcd.pkg.v3 go_uber_org go_etcd_io.raft.v3

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open etcd_dist.Skel
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]

open go_etcd_io.etcd.api.v3
set_option maxHeartbeats 1600000

/-- Preserve the held family while projecting the publication certificate
needed by the lease-primary claim. -/
theorem EtcdServer.wp_applyEntryNormalCrFreshH [HasExt reflectExt] (γil g lw : GName) (qo : Option Qp) (W : WriterPr GF)
    (r : Option Nat) (IrB : backend.BNames → IProp GF) (QB : backend.BNames → w64 → IProp GF)
    {TMsch : Cluster → ApplyNames → TMFam GF}
    (tk : Option (ApplyLeaseTicket GF))
    (hpri : NormalPrimaryOps tk (fun γr _ w => crLink γr w γr.raft.raft.boot.length γil)
      (fun γr _ ls => W.P γr γr.raft.raft.boot.length ls) qo (ciSavedFreshAt g lw)
      (crHookAt (freshCITriple lw) (qo.getD (1 : Qp).half)) (fun cl => freshClaimRow cl r lw IrB QB) TMsch) :
    EtcdServer.applyEntryNormal.specOnCr (tk := tk) (GF := GF) (hG := hG)
      (fun γr _ w => crLink γr w γr.raft.raft.boot.length γil)
      (fun γr _ ls => W.P γr γr.raft.raft.boot.length ls) qo (ciSavedFreshAt g lw) (freshCITriple lw)
      (crHookAt (freshCITriple lw) (qo.getD (1 : Qp).half)) (TMsc := fun cl => freshClaimRow cl r lw IrB QB) (TMsch := TMsch)
      (Chan := fun γ w => { srvApi.srvChan γ w with loan := true }) := by
  refine EtcdServer.wp_applyEntryNormalCrBootOpt γil qo W (ciSavedFreshAt g lw) (freshCITriple lw)
    (fun cl => freshClaimRow cl r lw IrB QB) (TMsch := TMsch) (ciKitOk_savedFresh g lw (qo.getD (1 : Qp).half)).2
    (latePublished lw) ?_ (fun cl => freshClaimRow_claimLaw cl r lw IrB QB) tk hpri
  intro cl i t rt
  iintro #Ht
  iunfold freshCITriple at Ht
  icases Ht with ⟨-, #Hp⟩
  imodintro; iexact Hp

theorem EtcdServer.wp_applyCrFreshH [HasExt reflectExt] (γil g lw : GName) (qo : Option Qp) (W : WriterPr GF)
    (r : Option Nat) (IrB : backend.BNames → IProp GF) (QB : backend.BNames → w64 → IProp GF)
    {TMsch : Cluster → ApplyNames → TMFam GF}
    (tk : Option (ApplyLeaseTicket GF))
    (hpri : NormalPrimaryOps tk (fun γr _ w => crLink γr w γr.raft.raft.boot.length γil)
      (fun γr _ ls => W.P γr γr.raft.raft.boot.length ls) qo (ciSavedFreshAt g lw)
      (crHookAt (freshCITriple lw) (qo.getD (1 : Qp).half)) (fun cl => freshClaimRow cl r lw IrB QB) TMsch) :
    EtcdServer.apply.specTicket (GF := GF) (hG := hG) tk (selCrLink γil)
      (fun γr _ ls => W.P γr γr.raft.raft.boot.length ls) qo (ciSavedFreshAt g lw) (freshCITriple lw)
      (crHookAt (freshCITriple lw) (qo.getD (1 : Qp).half)) (TMsc := fun cl => freshClaimRow cl r lw IrB QB) (TMsch := TMsch)
      (Chan := fun γ w => { srvApi.srvChan γ w with loan := true }) := by
  have hN := EtcdServer.wp_applyEntryNormalCrFreshH γil g lw qo W r IrB QB (TMsch := TMsch) tk hpri
  have hci := (ciKitOk_savedFresh (GF := GF) g lw (qo.getD (1 : Qp).half)).2
  exact EtcdServer.apply.wp_proofAtTicket tk _ _ (entryOpsSelCr γil qo W)
    zap.Logger.wp_Debug zap.wp_Int' zap.wp_Uint64 zap.wp_Stringer consistentIndex.wp_ConsistentIndex
    consistentIndex.wp_SetConsistentApplyingIndex consistentIndex.wp_SetConsistentIndex
    raftpb.Entry.wp_GetIndex raftpb.Entry.wp_GetTerm raftpb.Entry.wp_GetType (specOn_selCr γil W (TMsch := TMsch) hN)
    EtcdServer.wp_setAppliedIndex EtcdServer.wp_setTerm pbutil.wp_MustUnmarshalMessage
    EtcdServer.wp_applyConfChange raftpb.ConfChange.wp_GetId membership.RaftCluster.wp_Members
    mvcc.api.mvccApi_persistent_law_holds mvcc.api.mvccApi_mvccState_reachable_law_holds
    (crHookAt_kit _ (ciSavedFreshAt g lw) (freshCITriple lw) hci)
    (by
      intro γ ci cl TM lw f
      unfold crHookAt
      iintro ⟨-, %h⟩
      ipureintro; exact fun _ => h)

/-- Fresh startup retains the zero-or-published guard through both
snapshot creation and the final commit. -/
theorem EtcdServer.wp_batchCrFreshH [HasExt reflectExt] (γil g lw : GName) (qo : Option Qp)
    (r : Option Nat) (IrB : backend.BNames → IProp GF) (QB : backend.BNames → w64 → IProp GF)
    (L : SrvLent GF) (hmono : SrvLent.monoOpt (some L))
    (hrm : SrvLent.rmOptTH (fun cl => freshClaimRow cl r lw IrB QB) (fun cl => heldClaimRow (freshRtMeta cl r lw) lw IrB QB) (some L))
    (hQ : ∀ γ, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ QB γ a ==∗ QB γ b))
    (row : SnapshotRow (GF := GF)) (hpri : PrimaryLaw L) :
    EtcdServer.applyAll.specBatch (GF := GF) (hG := hG) (some L) (selCrLink γil)
      (fun γr _ ls => savedWriterPr.P γr γr.raft.raft.boot.length ls) qo (ciSavedFreshAt g lw) (freshCITriple lw)
      (crHookAt (freshCITriple lw) (qo.getD (1 : Qp).half)) (TMsc := fun cl => freshClaimRow cl r lw IrB QB)
      (TMsch := fun cl => heldClaimRow (freshRtMeta cl r lw) lw IrB QB)
      (be := row.be) (Chan := fun γ w => { srvApi.srvChan γ w with loan := true }) :=
  EtcdServer.wp_batchCr γil qo savedWriterPr (TMsch := fun cl => heldClaimRow (freshRtMeta cl r lw) lw IrB QB) L hmono hrm hpri
    (EtcdServer.wp_applyCrFreshH γil g lw qo savedWriterPr r IrB QB
      (TMsch := fun cl => heldClaimRow (freshRtMeta cl r lw) lw IrB QB))
    (ciSavedFreshAt_srvCIP g lw)
    (fun cl => freshClaimRow_freezeDH cl r lw g IrB QB hQ) (fun cl => freshClaimRow_freezeH cl r lw g IrB QB hQ)
    (fun cl => freshClaimRow_obs cl r lw IrB QB) row

end linked
end EtcdGrove
end Perennial

set_option maxHeartbeats 2200000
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

theorem memberPinned_batchFreshH [HasExt reflectExt] (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF)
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
      (TMsch := fun cl => heldClaimRow (freshRtMeta cl r lw) lw IrB QB)
      (be := (SnapshotRow.guarded p backend.backend.wp_Snapshot).be)
      (Chan := fun γ w => { srvApi.srvChan γ w with loan := true }) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro M
  exact wp_batch_withNames δ (TMsch := fun cl => heldClaimRow (freshRtMeta cl r lw) lw IrB QB)
    (EtcdServer.wp_batchCrFreshH γil g lw (some (1 : Qp).half.half)
    r IrB QB M (memberPinned_mono c d bl i π a L γw γd γf δ p s k0)
    (memberPinned_rmT c d bl i π a L γw γd γf δ p s k0
      (fun cl => freshClaimRow cl r lw IrB QB) (TMfh := fun cl => heldClaimRow (freshRtMeta cl r lw) lw IrB QB)) hQ
    (SnapshotRow.guarded p backend.backend.wp_Snapshot)
    (memberPinned_primaryLaw c d bl i π a L γw γd γf δ p s k0))

/-- The same pinned job with the writer name carried in the snapshot row. -/
theorem memberPinned_batchFreshH_atWriter [HasExt reflectExt] (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF)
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
      (TMsch := fun cl => heldClaimRow (freshRtMeta cl r lw) lw IrB QB)
      (be := ((SnapshotRow.guarded p backend.backend.wp_Snapshot).atWriter lw).be)
      (Chan := fun γ w => { srvApi.srvChan γ w with loan := true }) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro M
  exact wp_batch_withNames δ (TMsch := fun cl => heldClaimRow (freshRtMeta cl r lw) lw IrB QB)
    (EtcdServer.wp_batchCrFreshH γil g lw (some (1 : Qp).half.half)
    r IrB QB M (memberPinned_mono c d bl i π a L γw γd γf δ p s k0)
    (memberPinned_rmT c d bl i π a L γw γd γf δ p s k0
      (fun cl => freshClaimRow cl r lw IrB QB) (TMfh := fun cl => heldClaimRow (freshRtMeta cl r lw) lw IrB QB)) hQ
    ((SnapshotRow.guarded p backend.backend.wp_Snapshot).atWriter lw)
    (memberPinned_primaryLaw c d bl i π a L γw γd γf δ p s k0))

end X04
end memberPin
end Perennial.EtcdGrove.etcd_dist.Skel
