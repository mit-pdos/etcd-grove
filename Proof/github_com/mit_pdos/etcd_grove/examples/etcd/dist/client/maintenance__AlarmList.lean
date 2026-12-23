/- Maintenance.AlarmList on a singleton client. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MaintEndpoint
public import Spec.go_etcd_io.etcd.client.v3.retryMaintenanceClient__Alarm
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

omit client_sem in
private theorem safeAlarms_of_recv (ms : List AlarmMemC) (ps : List Loc)
    (h : ∀ m ∈ ms, m.alarm ≠ W32 2) :
    ([∗list] m;q ∈ ms;ps, q.[etcdserverpb.AlarmMember, go!"Alarm"] ↦□ m.alarm) ⊢
    [∗list] p ∈ ps, safeAlarm (GF := GF) p := by
  induction ps generalizing ms with
  | nil =>
    iintro -
    iapply BigSepL.bigSepL_nil.2
    iempintro
  | cons p ps ih =>
    iintro H
    cases ms with
    | nil =>
      ihave %h0 := BigSepL2.bigSepL2_nil_inv_left $$ H
      cases h0
    | cons m ms =>
      icases BigSepL2.bigSepL2_cons.1 $$ H with ⟨Hf, Hs⟩
      iapply BigSepL.bigSepL_cons.2
      isplitl [Hf]
      · iunfold safeAlarm
        iexists m.alarm
        iframe Hf
        ipureintro; exact h m (List.mem_cons_self ..)
      iapply ih ms (fun n hn => h n (List.mem_cons_of_mem _ hn))
      iexact Hs

theorem maintenance.AlarmList.wp_proof (Member : GoString → IProp GF)
    [∀ ep, Persistent (Member ep)] (H : w64 → w64 → w32 → IProp GF)
    (svc : ∀ ep, Member ep ⊢ maintService H ep)
    (wp_retry : retryMaintenanceClient.Alarm.spec (GF := GF) (hG := hG))
    (wp_ContextError : ContextError.spec (GF := GF) (hG := hG)) :
    alarmListCall (maintenanceReceiver Member) := by
  intro mp ep ctx cd
  wp_start as ⟨Hlt, #Hrec, #Hctx, #Hce⟩
  iunfold maintenanceReceiver at Hrec
  icases Hrec with ⟨%cl, %main, #Ho, #Hep, #Hready, #Hmain, #Hmember⟩
  ihave #Hsvc := svc ep $$ Hmember
  iunfold maintService at Hsvc
  icases Hsvc with ⟨-, -, #Hrpc⟩
  icases maint_outMD ctx cd $$ Hctx with ⟨%om, #Hom⟩
  iunfold maintenanceObjS at Ho
  icases Ho with ⟨%rm, %sl, %f, #Hremote, #Hrm, #Hopts, #Hco, #Hdf, #Hdial, -⟩
  iunfold callOptsAt at Hco
  icases Hco with ⟨%vs, #Hsl, %Hcap, #Hok, -⟩
  ihave #Hconn : isEtcdConn main [ep] $$ []
  · iapply isEtcdConnG_ready cl main [ep]; iframe Hready Hmain
  (try wp_auto)
  wp_apply wp_retry rm main [ep] (maintSpecMd etcdAlarmSpecV)
      (fun a : AlarmRespC => iprop(⌜∀ m ∈ a.alarms, m.alarm ≠ W32 2⌝))
      ctx om cd _ _ sl vs $$ [Hlt «$r0»] as %resp %err ⟨Hlt, -, Hres⟩
  · iframe #
    iframe
    isplitr
    · iintro !>
      inext
      iunfold attemptPre
      iintro %md -
      unfold maintSpecMd etcdAlarmSpecV
      isplitr
      · isplitr
        · ipureintro; rfl
        iintro %m Hm
        iexact Hm
      iintro !> %_
      itrivial
    isplitl []
    · ipureintro; exact Hcap
    ipureintro; rfl
  iunfold alarmCallOut at Hres
  icases Hres with (⟨%Herr, %m, #Hm, HQ⟩ | ⟨%Herr, #Hse⟩)
  · subst Herr
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    ileft
    isplitl []
    · ipureintro; rfl
    iunfold maintAlarmRecv at Hm
    icases Hm with ⟨-, %asl, %ps, #Hf, #Hps, #Hsafe⟩
    iexists asl, ps
    iframe Hf Hps
    icases HQ with %hs
    iapply safeAlarms_of_recv m.alarms ps hs
    iexact Hsafe
  · obtain ⟨Hne, Hce', -⟩ := Herr
    cases err with
    | nil => exact absurd rfl Hne
    | ok ei => ?_
    (try wp_auto)
    ihave ⟨%mC, #HmC⟩ := go_etcd_io.etcd.cache.v3.statusErrOk_descIs _ $$ Hse
    wp_apply wp_ContextError ctx cd (GoInterface.ok ei) mC $$ [$Hse $HmC] as %err' ⟨%Herr', -, -, -⟩
    · iframe #; ipureintro; exact fun _ => Hce'
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    iright
    ipureintro; exact (Herr'.2 Hne).1

end Perennial.EtcdGrove.etcd_dist_client
