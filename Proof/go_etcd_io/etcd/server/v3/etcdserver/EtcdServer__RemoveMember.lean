/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__RemoveMember.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__RemoveMember
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__checkMembershipOperationPermission
public import Spec.go_etcd_io.raft.v3.raftpb.ConfChangeType__Enum

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem EtcdServer.RemoveMember.wp_proof
    (hChk : EtcdServer.checkMembershipOperationPermission.spec (GF := GF) (hG := hG))
    (hEnum : raftpb.ConfChangeType.Enum.spec (GF := GF) (hG := hG)) :
    EtcdServer.RemoveMember.spec (GF := GF) (hG := hG) := by
  intro s E ctx cd tok au id Pin Pm Qm Qin n
  wp_start as ⟨#Hau, #Hlb, #Hctx, #Hlib, #HtokA, #Hdis, HRD, HPin, HPm, #Hmay, #Hconf⟩
  ihave #HtokC := auth.tokGate_of_au au E.authMode (GoInterface.ok ctx) tok $$ [$HtokA $Hdis]
  iunfold mayRemoveOk at Hmay
  iunfold configureRemoveOk at Hconf
  (try wp_auto)
  wp_apply (hChk s E ctx cd tok au n) $$ [$HRD] as %err ⟨HRD, #HoutC, #Hvar⟩
  · iframe #
  ihave #Hout := adminOut_of_C _ _ _ _ _ $$ HoutC
  iunfold adminOut at Hout
  icases Hout with ⟨#Herr, #Htok⟩
  (try wp_auto)
  rcases err with ei | _
  · (try wp_auto)
    iapply HΦ
    iframe HRD
    iright
    iframe HPin
    isplitr
    · ipureintro; intro h; cases h
    ileft
    iframe HPm Herr
    iunfold adminOutC at HoutC
    icases HoutC with ⟨-, #Hw⟩
    iapply Hw; intro h; cases h
  · (try wp_auto)
    wp_apply Hmay $$ [$HPm] as %errm Hqm
    (try wp_auto)
    rcases errm with em | _
    · (try wp_auto)
      iapply HΦ
      iframe HRD
      iright
      iframe HPin
      isplitr
      · ipureintro; intro h; cases h
      iright
      iexact Hqm
    · (try wp_auto)
      ihave #Hpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
      · iPkgInit
      try rw [show go_etcd_io.raft.v3.raftpb.ConfChangeRemoveNode =
        #((W32 1 : go_etcd_io.raft.v3.raftpb.ConfChangeType)) from rfl]
      haveI : go.NotInterface go.int32 := ⟨by unfold go.int32; trivial⟩
      wp_apply (hEnum (W32 1)) as %tp Htp
      (try wp_auto)
      ispecialize Htok $$ %rfl
      icases Htok with ⟨%ai, #Htk⟩
      ispecialize Hconf $$ %ai
      wp_apply Hconf $$ [$HPin $HRD $Hqm $cc $Htp $«$v1»] as %sl %err2 ⟨HRD, HQ⟩
      · iframe #; ipureintro; exact ⟨rfl, rfl⟩
      (try wp_auto)
      iapply HΦ
      iframe HRD
      ileft
      iexact HQ

end proof

end EtcdGrove
end Perennial
