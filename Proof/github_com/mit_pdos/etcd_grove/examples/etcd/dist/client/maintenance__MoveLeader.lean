/- Maintenance.MoveLeader on a singleton client: the generic client spec at the member's
MoveLeader entry, on the client's own connection. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MaintMoveLeaderCall
public import Spec.go_etcd_io.etcd.client.v3.maintenance__MoveLeader

@[expose] public section

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1800000

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client etcd_dist EtcdPb go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem maintenance.MoveLeader.wp_proofDist (Member : GoString → IProp GF)
    [∀ ep, Persistent (Member ep)]
    (svc : ∀ ep, Member ep ⊢ moveLeaderService ep)
    (wp_MoveLeader : maintenance.MoveLeader.spec (GF := GF) (hG := hG)) :
    moveLeaderCall (maintenanceReceiver Member) := by
  intro mp ep ctx cd t
  iintro %Φ ⟨#Hpkg, Hlt, #Hrec, #Hctx, #Hce⟩ HΦ
  iunfold maintenanceReceiver at Hrec
  icases Hrec with ⟨%cl, %main, #Ho, -, #Hready, #Hmain, #Hmember⟩
  ihave #Hrpc := svc ep $$ Hmember
  iunfold moveLeaderService at Hrpc
  icases maint_outMD ctx cd $$ Hctx with ⟨%om, #Hom⟩
  ihave #Hremote := maintenanceObjS_remote cl mp main $$ Ho
  ihave #Hconn : isEtcdConn main [ep] $$ []
  · iapply isEtcdConnG_ready cl main [ep]; iframe Hready Hmain
  wp_apply wp_MoveLeader mp main [ep] (maintSpecMd etcdMoveLeaderSpecV)
      (fun _ : MoveLeaderRespC => iprop(True)) ctx om cd t $$ [Hlt]
      as %resp %err ⟨Hlt, -⟩
  · iframe #
    iframe
    iintro !>
    inext
    iunfold attemptPre
    iintro %md -
    unfold maintSpecMd etcdMoveLeaderSpecV
    isplitr
    · isplitr
      · ipureintro; rfl
      iintro %m
      itrivial
    iintro !> %_
    itrivial
  iapply HΦ
  iframe Hlt

end Perennial.EtcdGrove.etcd_dist_client
