/- `maintenance.Downgrade` on a client of one member (#102 item 10): the generic client spec at the member's
Downgrade entry (`etcdDowngradeSpecV`), on the client's own connection. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MaintDowngradeCall
public import Spec.go_etcd_io.etcd.client.v3.maintenance__Downgrade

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

theorem maintenance.Downgrade.wp_proofDist (Member : GoString → IProp GF)
    [∀ ep, Persistent (Member ep)]
    (svc : ∀ ep, Member ep ⊢ downgradeService ep)
    (wp_Downgrade : maintenance.Downgrade.spec (GF := GF) (hG := hG)) :
    maintDowngradeCall (maintenanceReceiver Member) := by
  intro mp ep ctx cd action ver
  iintro %Φ ⟨#Hpkg, Hlt, #Hrec, #Hctx, #Hce, %Hq⟩ HΦ
  obtain ⟨Hreq, Hsz⟩ := Hq
  iunfold maintenanceReceiver at Hrec
  icases Hrec with ⟨%cl, %main, #Ho, -, #Hready, #Hmain, #Hmember⟩
  ihave #Hrpc := svc ep $$ Hmember
  iunfold downgradeService at Hrpc
  icases maint_outMD ctx cd $$ Hctx with ⟨%om, #Hom⟩
  ihave #Hremote := maintenanceObjS_remote cl mp main $$ Ho
  ihave #Hconn : isEtcdConn main [ep] $$ []
  · iapply isEtcdConnG_ready cl main [ep]; iframe Hready Hmain
  wp_apply wp_Downgrade mp main [ep] (maintSpecMd etcdDowngradeSpecV)
      (fun _ : DowngradeRespC => iprop(⌜srvDgOk ⟨action, ver, []⟩⌝)) ctx om cd action ver $$ [Hlt]
      as %resp %err ⟨Hlt, -, Hout⟩
  · iframe #
    iframe
    isplitl []
    · iintro -
      iintro !>
      inext
      iunfold attemptPre
      iintro %md -
      unfold maintSpecMd etcdDowngradeSpecV
      isplitr
      · isplitr
        · ipureintro; exact ⟨rfl, Hreq⟩
        iintro %m %Hok
        ipureintro; exact Hok
      iintro !> %_
      itrivial
    ipureintro; exact Hsz
  iapply HΦ
  iframe Hlt
  iunfold downgradeCallOut at Hout
  icases Hout with (⟨-, %m, -, %Hok⟩ | ⟨%Hne, -⟩)
  · ipureintro; exact fun _ => Hok
  · ipureintro; exact fun h => absurd h Hne.1

end Perennial.EtcdGrove.etcd_dist_client
