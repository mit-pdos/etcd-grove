/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/membership/RaftCluster__DowngradeInfo.lean`
(#85 dgver, 2026-12-04): under the cluster's mutex, the downgrade slot (`rcDgSlot`, the lock invariant's
since coordinator-E #85 7398828516 Q1): nil gives a fresh `{Enabled: false}`, a read-only record a fresh
copy of its two fields. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__DowngradeInfo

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

theorem membership.RaftCluster.DowngradeInfo.wp_proof :
    membership.RaftCluster.DowngradeInfo.spec (GF := GF) (hG := hG) := by
  intro c
  wp_start as #Hrc
  iunfold membership.isRaftCluster at Hrc
  iunfold membership.isRaftClusterU at Hrc
  icases Hrc with ⟨%U, %γcv, #Hrc⟩
  iunfold membership.isRaftClusterV at Hrc
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_with_defer as %defer defer
  wp_method_call
  wp_call
  icases Hrc with ⟨%γHrc, #Hrc⟩
  wp_apply sync.Mutex.wp_Lock $$ [$Hrc] as ⟨Hlocked, Hinv⟩
  iunfold membership.rcLockInv at Hinv
  icases Hinv with ⟨%mm, %mem, Hmem, %Hsz, %Hv, #Hloc, %rp, Hrf, Hrm, Hslot, Hdg⟩
  iunfold membership.rcDgSlot at Hdg
  icases Hdg with ⟨%dp, Hdp, Hcase⟩
  wp_auto
  wp_if_destruct
  · -- `c.downgradeInfo == nil`: a fresh `{Enabled: false}`
    wp_method_call
    wp_call
    wp_apply sync.Mutex.wp_Unlock $$ [$Hrc $Hlocked Hmem Hrf Hrm Hslot Hdp]
    · inext
      iunfold membership.rcLockInv
      iexists mm, mem
      iframe Hmem Hloc
      isplitr
      · ipureintro; exact Hsz
      isplitr
      · ipureintro; exact Hv
      iexists rp
      iframe Hrf Hrm Hslot
      iapply membership.rcDgSlot_null
      iexact Hdp
    (try wp_auto)
    iapply HΦ
    iexists _, _
    iframe
    ipureintro; intro h; cases h
  · -- a read-only record: a fresh copy of its fields
    icases Hcase with (%Hn | ⟨%d, #Hd, %Hdt⟩)
    · exact absurd Hn Hif
    ihave #Hd' := Hd
    iStructNamedSuffix Hd' "D"
    wp_auto
    wp_method_call
    wp_call
    wp_apply sync.Mutex.wp_Unlock $$ [$Hrc $Hlocked Hmem Hrf Hrm Hslot Hdp]
    · inext
      iunfold membership.rcLockInv
      iexists mm, mem
      iframe Hmem Hloc
      isplitr
      · ipureintro; exact Hsz
      isplitr
      · ipureintro; exact Hv
      iexists rp
      iframe Hrf Hrm Hslot
      iunfold membership.rcDgSlot
      iexists dp
      iframe Hdp
      iright
      iexists d
      iframe Hd
      ipureintro; exact Hdt
    (try wp_auto)
    iapply HΦ
    iexists _, _
    iframe
    ipureintro; exact Hdt

end proof

end EtcdGrove
end Perennial
