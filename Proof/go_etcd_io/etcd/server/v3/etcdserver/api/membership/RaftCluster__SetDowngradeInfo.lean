/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/membership/RaftCluster__SetDowngradeInfo.lean`
(cluster-writers, 2026-12-08): under the cluster's mutex, the record made read-only, with `shouldApplyV3`
the backend's save by the caller's triple, then the downgrade slot set to the record.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__SetDowngradeInfo

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

set_option maxHeartbeats 1000000 in
theorem membership.RaftCluster.SetDowngradeInfo.wp_proof :
    membership.RaftCluster.SetDowngradeInfo.spec (GF := GF) (hG := hG) := by
  intro c RM d di v3 dqb bi Ps Qs hdi
  wp_start as ⟨#Hrc, Hd, Hbe, Hsv⟩
  iunfold membership.isRaftClusterG at Hrc
  iunfold membership.isRaftClusterGU at Hrc
  icases Hrc with ⟨%U, %γcv, #Hrc⟩
  ipersist Hd
  wp_apply wp_with_defer as %defer defer
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_method_call
  wp_call
  icases Hrc with ⟨%γHrc, #Hrc⟩
  wp_apply sync.Mutex.wp_Lock $$ [$Hrc] as ⟨Hlocked, Hinv⟩
  iunfold membership.rcLockInvG at Hinv
  icases Hinv with ⟨%ms, %mem, Hmem, %Hsz, %lid, %rp, %rm, #Hlid, Hrf, Hrm, HRMi, Hver, Hdg⟩
  iunfold membership.rcDgSlot at Hdg
  icases Hdg with ⟨%dp, Hdgf, -⟩
  (try wp_auto)
  cases v3
  · simp only [Bool.false_eq_true, ↓reduceIte]
    (try wp_auto)
    wp_method_call
    wp_call
    wp_apply sync.Mutex.wp_Unlock $$ [$Hrc $Hlocked Hmem Hrf Hrm HRMi Hver Hdgf]
    · inext
      iunfold membership.rcLockInvG
      iexists ms, mem
      iframe Hmem
      isplitr
      · ipureintro; exact Hsz
      iexists _, rp, rm
      iframe Hrf Hrm Hver HRMi
      iframe #
      iunfold membership.rcDgSlot
      iexists d
      iframe Hdgf
      iright; iexists di; iframe Hd; ipureintro; exact hdi
    (try wp_auto)
    iapply HΦ
    iframe
  · simp only [↓reduceIte]
    icases Hsv with ⟨#Hsave, HPs⟩
    iunfold membership.beSaveDgOk at Hsave
    (try wp_auto)
    wp_bind (App (Val #(methods bi.ty go!"MustSaveDowngradeToBackend" bi.v)) (Val #d))
    iapply Hsave $$ [HPs]
    · iframe; iframe #
    inext
    iintro HQs
    (try wp_auto)
    wp_method_call
    wp_call
    wp_apply sync.Mutex.wp_Unlock $$ [$Hrc $Hlocked Hmem Hrf Hrm HRMi Hver Hdgf]
    · inext
      iunfold membership.rcLockInvG
      iexists ms, mem
      iframe Hmem
      isplitr
      · ipureintro; exact Hsz
      iexists _, rp, rm
      iframe Hrf Hrm Hver HRMi
      iframe #
      iunfold membership.rcDgSlot
      iexists d
      iframe Hdgf
      iright; iexists di; iframe Hd; ipureintro; exact hdi
    (try wp_auto)
    iapply HΦ
    iframe

end proof

end EtcdGrove
end Perennial
