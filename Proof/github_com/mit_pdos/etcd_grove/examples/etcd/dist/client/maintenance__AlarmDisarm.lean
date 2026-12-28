/- Maintenance.AlarmDisarm of a listed `NOSPACE` alarm (`alarmDisarmCall`): one repeatable `Alarm` RPC, the right to disarm
spent before. Lean-first (no Rocq counterpart). -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.QuotaCalls
public import Spec.go_etcd_io.etcd.client.v3.retryMaintenanceClient__Alarm
public import Spec.go_etcd_io.etcd.client.v3.ContextError

@[expose] public section

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1800000

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client etcd_dist EtcdPb go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem maintenance.AlarmDisarm.wp_proof (γ : KVNames)
    (wp_retry : retryMaintenanceClient.Alarm.spec (GF := GF) (hG := hG))
    (wp_ContextError : ContextError.spec (GF := GF) (hG := hG)) :
    alarmDisarmCall (GF := GF) (hG := hG) γ := by
  intro mp am m eps ctx cd hns
  wp_start as ⟨Hlt, #Hrec, #Hctx, #Hce, #Ham, #Hsent⟩
  iunfold alarmReceiver at Hrec
  icases Hrec with ⟨%main, #Ho, #Hconn, #Hrpc⟩
  icases maint_outMD ctx cd $$ Hctx with ⟨%om, #Hom⟩
  iunfold maintenanceRemoteAt at Ho
  icases Ho with ⟨%rm, %sl, #Hremote, #Hrm, #Hopts, #Hco⟩
  iunfold callOptsAt at Hco
  icases Hco with ⟨%vs, #Hsl, %Hcap, #Hok, -⟩
  iunfold alarmMemberAt at Ham
  icases Ham with ⟨#Hmid, #Hal⟩
  ihave #Hmid' : am.[go_etcd_io.etcd.client.v3.AlarmMember, go!"MemberID"] ↦□ m.memberID $$ []
  · iexact Hmid
  ihave #Hal' : am.[go_etcd_io.etcd.client.v3.AlarmMember, go!"Alarm"] ↦□ m.alarm $$ []
  · iexact Hal
  rw [hns]
  have hn : (alarmTyNoSpace = W32 0) = False := by decide
  (try wp_auto)
  -- the alarm has a type, whichever its member: the request is sent, no listing
  wp_if_destruct
  all_goals
    (try wp_auto)
    wp_apply wp_retry rm main eps (maintSpecMd (etcdAlarmSpecT γ))
        (fun _ : AlarmRespC => iprop(True))
        ctx om cd _ _ sl vs $$ [Hlt «$r0»] as %resp %err ⟨Hlt, -, Hres⟩
    · iframe #
      iframe
      isplitr
      · iintro !>
        inext
        iunfold attemptPre
        iintro %md -
        unfold maintSpecMd etcdAlarmSpecT
        isplitr
        · isplitr
          · ipureintro; exact ⟨rfl, Or.inr (Or.inr rfl)⟩
          isplitr
          · iright; iexact Hsent
          iintro %a %L₀ - -
          itrivial
        iintro !> %_
        itrivial
      isplitl []
      · ipureintro; exact Hcap
      ipureintro; rfl
    iunfold alarmCallOut at Hres
    icases Hres with (⟨%Herr, -⟩ | ⟨%Herr, #Hse⟩)
    · subst Herr
      (try wp_auto)
      iapply HΦ
      iframe Hlt
    · obtain ⟨Hne, Hce', -⟩ := Herr
      cases err with
      | nil => exact absurd rfl Hne
      | ok ei => ?_
      (try wp_auto)
      ihave ⟨%mC, #HmC⟩ := go_etcd_io.etcd.cache.v3.statusErrOk_descIs _ $$ Hse
      wp_apply wp_ContextError ctx cd (GoInterface.ok ei) mC $$ [$Hse $HmC] as %err' -
      · iframe #; ipureintro; exact fun _ => Hce'
      (try wp_auto)
      iapply HΦ
      iframe Hlt

end Perennial.EtcdGrove.etcd_dist_client
