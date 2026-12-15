module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FreshFreezeCi
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterFreezeHeld
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapSendBranch

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open go_etcd_io.etcd.server.v3.etcdserver.cindex _root_.Perennial.EtcdGrove.go_etcd_io.etcd.server.v3.storage

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]

/-- Shutdown needs no file image. It retains the same held row and frozen thread. -/
theorem tmFreezeLawH_of_image (cl : Cluster) (T : TMFam GF)
    (CIP : GName → GName → w64 → w64 → w64 → IProp GF) (U : ApplyNames → TMFam GF)
    (h : tmFreezeDLawH (GF := GF) (hG := hG) cl T CIP U) :
    tmFreezeLawH (GF := GF) (hG := hG) cl T CIP U := by
  intro hOn hSave hPut hUR hID hName hSafe Rw γA ci γ P W b bh lgh hP hc hH st hps Lk Pr Hk qo
  iintro H
  iapply commitReq_forgetImage γ P _ _ b _ _ (fun D => ∃ t : w64, metaIs D (ciEff γA st.k, t)) Pr Hk
  iapply (h hOn hSave hPut hUR hID hName hSafe Rw γA ci γ P W b bh lgh hP hc hH st hps Lk Pr Hk qo) $$ H

variable (cl : Cluster) (r : Option Nat) (lw g : GName)
  (IrB : BNames → IProp GF) (QB : BNames → w64 → IProp GF)

/-- At restart, freeze the selected writer and return the image at its effective index. -/
theorem rtClaimRow_freezeDH
    (hQ : ∀ γ, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ QB γ a ==∗ QB γ b)) :
    tmFreezeDLawH (GF := GF) (hG := hG) cl (rtClaimRow cl r lw IrB QB) (ciSavedAt g cl)
      (heldClaimRow (rtMeta cl r) lw IrB QB) := by
  intro hOn hSave hPut hUR hID hName hSafe Rw γA ci γ P W b bh lgh hP _hc hH st hps Lk Pr Hk qo
  unfold rtClaimRow
  iintro ⟨#Hconv,H⟩
  iapply commitReqD_freezeAt_rtHeld (Rw := Rw) _ cl r _ (ciSavedAt_rtProj g cl)
    hOn hSave hPut hUR hID hName hSafe γA ci γ P W b bh lgh hP hH st hps Lk Pr Hk
    iprop(IrB γ ∗ batchWrites lw γA.ph.q γA.ph.m0.1) (QB γ) (hQ γ) qo
  isplitr
  · iunfold srvHeldConv at Hconv; iintro !>; iapply Hconv $$ %qo %st
  iexact H

/-- Fresh saves also keep the publication marker through the held conversion. -/
theorem freshClaimRow_freezeDH
    (hQ : ∀ γ, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ QB γ a ==∗ QB γ b)) :
    tmFreezeDLawH (GF := GF) (hG := hG) cl (freshClaimRow cl r lw IrB QB) (ciSavedFreshAt g lw cl)
      (heldClaimRow (freshRtMeta cl r lw) lw IrB QB) := by
  intro hOn hSave hPut hUR hID hName hSafe Rw γA ci γ P W b bh lgh hP hc hH st hps Lk Pr Hk qo
  unfold freshClaimRow
  iintro ⟨#Hconv,H⟩
  iapply commitReqD_freezeAt_freshRt_ciHeld (Rw := Rw) _ cl r lw _ (ciSavedFreshAt_hCP g lw cl)
    (ciSavedFreshAt_hPub g lw cl) hOn hSave hPut hUR hID hName hSafe γA ci γ P W b bh lgh hP hc hH st hps Lk Pr Hk
    iprop(IrB γ ∗ batchWrites lw γA.ph.q γA.ph.m0.1) (QB γ) (hQ γ) qo
  isplitr
  · iunfold srvHeldConv at Hconv; iintro !>; iapply Hconv $$ %qo %st
  iexact H

theorem rtClaimRow_freezeH
    (hQ : ∀ γ, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ QB γ a ==∗ QB γ b)) :
    tmFreezeLawH (GF := GF) (hG := hG) cl (rtClaimRow cl r lw IrB QB) (ciSavedAt g cl)
      (heldClaimRow (rtMeta cl r) lw IrB QB) :=
  tmFreezeLawH_of_image cl _ _ _ (rtClaimRow_freezeDH cl r lw g IrB QB hQ)

theorem freshClaimRow_freezeH
    (hQ : ∀ γ, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ QB γ a ==∗ QB γ b)) :
    tmFreezeLawH (GF := GF) (hG := hG) cl (freshClaimRow cl r lw IrB QB) (ciSavedFreshAt g lw cl)
      (heldClaimRow (freshRtMeta cl r lw) lw IrB QB) :=
  tmFreezeLawH_of_image cl _ _ _ (freshClaimRow_freezeDH cl r lw g IrB QB hQ)

end laws
end Skel
end etcd_dist
end EtcdGrove
end Perennial
