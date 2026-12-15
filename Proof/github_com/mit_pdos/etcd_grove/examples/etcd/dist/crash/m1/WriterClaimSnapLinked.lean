/- Stage 1 snapshot observations use the ordinary metadata and lock floor.
Freezing also preserves the batch writer's evidence and advances the
backend-specific index resource when the stored index advances. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SavedRuntimeLaws
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterClaimRows
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapSendBranch

@[expose] public section
set_option linter.unusedSectionVars false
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

private theorem tmObsLaw_project (cl : Cluster) (T : TMFam GF)
    (hp : ∀ π γ P m, T π γ P iprop(True) (fun _ => iprop(True)) m ⊢
      metaTMR cl π γ P iprop(True) (fun _ => iprop(True)) m) :
    tmObsLaw (GF := GF) cl T := by
  intro γA γ P hP st tk SR rb SA ra c qo
  iintro #Hpk !> %d %r HY Hbl Hhk Hr
  iapply tmObsLaw_default cl γA γ P hP st tk SR rb SA ra c qo $$ Hpk %d %r HY [Hbl] Hhk Hr
  iunfold batchLockInv at Hbl
  icases Hbl with ⟨%mm, Hmt, HTM, Htok, Hreg, Hterm⟩
  iunfold batchLockInv
  iexists mm
  iframe Hmt Htok Hreg Hterm
  iapply hp $$ HTM

variable (cl : Cluster) (r : Option Nat) (lw : GName)
  (IrB : BNames → IProp GF) (QB : BNames → w64 → IProp GF)

theorem rtClaimRow_obs : tmObsLaw (GF := GF) cl (rtClaimRow cl r lw IrB QB) := by
  apply tmObsLaw_project
  intro π γ P m
  iintro H
  iunfold rtClaimRow at H
  ihave Hm := rtMeta_to_metaTMR cl r π γ P iprop(IrB γ ∗ batchWrites lw π.q π.m0.1) (QB γ) m $$ H
  rw [metaTMR_unfold] at *
  rw [metaTMR_unfold]
  icases Hm with ⟨Hkeys, -, Hq, -⟩
  isplitl [Hkeys]
  · iexact Hkeys
  iframe Hq

theorem freshClaimRow_obs : tmObsLaw (GF := GF) cl (freshClaimRow cl r lw IrB QB) := by
  apply tmObsLaw_project
  intro π γ P m
  iintro H
  iunfold freshClaimRow at H
  ihave Hm := freshRtMeta_to_metaTMR cl r lw π γ P iprop(IrB γ ∗ batchWrites lw π.q π.m0.1) (QB γ) m $$ H
  rw [metaTMR_unfold] at *
  rw [metaTMR_unfold]
  icases Hm with ⟨Hkeys, -, Hq, -⟩
  isplitl [Hkeys]
  · iexact Hkeys
  iframe Hq

theorem rtClaimRow_freeze (g : GName)
    (hQ : ∀ γ, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ QB γ a ==∗ QB γ b)) :
    tmFreezeLaw (GF := GF) (hG := hG) cl (rtClaimRow cl r lw IrB QB) (ciSavedAt g cl) := by
  intro hOn hSave hPut hUR hID hName hSafe Rw γA ci γ P W b bh lgh hP _hc hH st hps Lk Pr Hk qo
  exact commitReq_freezeAt_rt (Rw := Rw) cl r _ (ciSavedAt_rtProj g cl)
    hOn hSave hPut hUR hID hName hSafe γA ci γ P W b bh lgh hP hH st hps Lk Pr Hk
    iprop(IrB γ ∗ batchWrites lw γA.ph.q γA.ph.m0.1) (QB γ) (hQ γ) qo

theorem rtClaimRow_freezeD (g : GName)
    (hQ : ∀ γ, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ QB γ a ==∗ QB γ b)) :
    tmFreezeDLaw (GF := GF) (hG := hG) cl (rtClaimRow cl r lw IrB QB) (ciSavedAt g cl) := by
  intro hOn hSave hPut hUR hID hName hSafe Rw γA ci γ P W b bh lgh hP _hc hH st hps Lk Pr Hk qo
  exact commitReqD_freezeAt_rt (Rw := Rw) cl r _ (ciSavedAt_rtProj g cl)
    hOn hSave hPut hUR hID hName hSafe γA ci γ P W b bh lgh hP hH st hps Lk Pr Hk
    iprop(IrB γ ∗ batchWrites lw γA.ph.q γA.ph.m0.1) (QB γ) (hQ γ) qo

end laws
end Skel
end etcd_dist
end EtcdGrove
end Perennial
