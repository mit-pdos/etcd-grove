/- Maintenance.HashKV on a singleton client. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MaintEndpoint
public import Spec.go_etcd_io.etcd.client.v3.retryMaintenanceClient__HashKV
public import Spec.go_etcd_io.etcd.client.v3.ContextError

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

theorem maintenance.HashKV.wp_proof (Member : GoString → IProp GF)
    [∀ ep, Persistent (Member ep)] (H : w64 → w64 → w32 → IProp GF)
    (γ : KVNames) (svc : ∀ ep, Member ep ⊢ maintService γ H ep)
    (wp_retry : retryMaintenanceClient.HashKV.spec (GF := GF) (hG := hG))
    (wp_ContextError : ContextError.spec (GF := GF) (hG := hG))
    (wp_Close : grpc.ClientConn.Close.spec (GF := GF) (hG := hG)) :
    hashKVCall (maintenanceReceiver Member) H := by
  intro mp ep ctx cd rev hrev
  wp_start as ⟨Hlt, #Hrec, #Hctx, #Hce⟩
  iunfold maintenanceReceiver at Hrec
  icases Hrec with ⟨%cl, %main, #Ho, #Hep, #Hready, #Hmain, #Hmember⟩
  ihave #Hsvc := svc ep $$ Hmember
  iunfold maintService at Hsvc
  icases Hsvc with ⟨-, #Hrpc, -⟩
  icases maint_outMD ctx cd $$ Hctx with ⟨%om, #Hom⟩
  iunfold maintenanceObjS at Ho
  icases Ho with ⟨%rm, %sl, %f, #Hremote, #Hrm, #Hopts, #Hco, #Hdf, #Hdial, -⟩
  iunfold callOptsAt at Hco
  icases Hco with ⟨%vs, #Hsl, %Hcap, #Hok, -⟩
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply (maintenanceDial_ready cl main ep f) $$ [$Hlt $Hep $Hdial $Hready $Hmain]
    as %r %conn %cancel ⟨Hlt, #Hr, #Hconn, Hcancel⟩
  (try wp_auto)
  wp_apply wp_retry r conn [ep] (maintSpecMd (etcdHashKVSpecV H))
      (fun a : HashKVRespC => H a.hashRevision a.compactRevision a.hash)
      ctx om cd _ _ sl vs $$ [Hlt «$a1»] as %resp %err ⟨Hlt, -, Hres⟩
  · iframe #
    iframe
    isplitr
    · iintro !>
      inext
      iunfold attemptPre
      iintro %md -
      unfold maintSpecMd etcdHashKVSpecV
      isplitr
      · isplitr
        · ipureintro; exact ⟨rfl, hrev⟩
        iintro %m Hm
        iexact Hm
      iintro !> %_
      itrivial
    isplitl []
    · ipureintro; exact Hcap
    ipureintro; rfl
  iunfold hashKVCallOut at Hres
  icases Hres with (⟨%Herr, %m, #Hm, HQ⟩ | ⟨%Herr, #Hse⟩)
  · subst Herr
    (try wp_auto)
    wp_apply (maintenanceCancel_close wp_Close cancel conn ep) $$ [$Hcancel $Hconn]
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    ileft
    isplitl []
    · ipureintro; rfl
    iunfold maintHashRecv at Hm
    icases Hm with ⟨-, #Hr, #Hc, #Hx⟩
    iexists m.hashRevision, m.compactRevision, m.hash
    iframe HQ
    iframe Hr Hc Hx
  · obtain ⟨Hne, Hce', -⟩ := Herr
    cases err with
    | nil => exact absurd rfl Hne
    | ok ei => ?_
    (try wp_auto)
    ihave ⟨%mC, #HmC⟩ := go_etcd_io.etcd.cache.v3.statusErrOk_descIs _ $$ Hse
    wp_apply wp_ContextError ctx cd (GoInterface.ok ei) mC $$ [$Hse $HmC] as %err' ⟨%Herr', -, -, -⟩
    · iframe #; ipureintro; exact fun _ => Hce'
    (try wp_auto)
    wp_apply (maintenanceCancel_close wp_Close cancel conn ep) $$ [$Hcancel $Hconn]
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    iright
    ipureintro; exact (Herr'.2 Hne).1

end Perennial.EtcdGrove.etcd_dist_client
