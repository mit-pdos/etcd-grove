/- Maintenance.AlarmList: `alarmListCallT`, at any endpoints and tied to the cluster's log; `alarmListCall`, what the
maintenance workload needs of it, is its corollary. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MaintEndpoint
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

/-- The alarms a `GET` of every type lists: all `NOSPACE`, and if there is one the alarm was on. -/
private theorem alarmList_get (S : AlarmSet) (ms : List AlarmMemC)
    (h : alarmMemsOk (alarmModelOf ⟨W32 0, W64 0, W32 0, []⟩) S ms) :
    (∀ m ∈ ms, m.alarm = alarmTyNoSpace) ∧ (ms ≠ [] → alarmHas S alarmTyNoSpace = true) := by
  refine ⟨h.noSpace (Or.inl rfl), fun hne => ?_⟩
  have hS : apply.alarmReplyOf (alarmModelOf ⟨W32 0, W64 0, W32 0, []⟩) S = S := by
    unfold apply.alarmReplyOf alarmGetOf
    rw [if_pos (show (alarmModelOf ⟨W32 0, W64 0, W32 0, []⟩).action = apply.alarmActGet from rfl),
      if_pos (show (alarmModelOf ⟨W32 0, W64 0, W32 0, []⟩).alarm = 0 from rfl)]
  have hp := h.1
  rw [hS] at hp
  obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil ms hne
  obtain ⟨p, hpS, -⟩ := List.mem_map.mp (hp.mem_iff.mp hm)
  exact List.any_eq_true.mpr ⟨p, hpS, by simpa using h.2 p hpS⟩

theorem maintenance.AlarmList.wp_proofT (γ : KVNames)
    (wp_retry : retryMaintenanceClient.Alarm.spec (GF := GF) (hG := hG))
    (wp_ContextError : ContextError.spec (GF := GF) (hG := hG)) :
    alarmListCallT (GF := GF) (hG := hG) γ := by
  intro mp eps ctx cd
  wp_start as ⟨Hlt, #Hrec, #Hctx, #Hce⟩
  iunfold alarmReceiver at Hrec
  icases Hrec with ⟨%main, #Ho, #Hconn, #Hrpc⟩
  icases maint_outMD ctx cd $$ Hctx with ⟨%om, #Hom⟩
  iunfold maintenanceRemoteAt at Ho
  icases Ho with ⟨%rm, %sl, #Hremote, #Hrm, #Hopts, #Hco⟩
  iunfold callOptsAt at Hco
  icases Hco with ⟨%vs, #Hsl, %Hcap, #Hok, -⟩
  (try wp_auto)
  wp_apply wp_retry rm main eps (maintSpecMd (etcdAlarmSpecT γ))
      (fun a : AlarmRespC => iprop(⌜∀ m ∈ a.alarms, m.alarm = alarmTyNoSpace⌝ ∗
        (⌜a.alarms ≠ []⌝ → ∃ r : Nat, alarmListed γ r)))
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
        · ipureintro; exact ⟨rfl, Or.inl rfl⟩
        isplitr
        · ileft; ipureintro; show (W32 0 : w32) ≠ W32 2; decide
        iintro %m %L₀ HL %hm
        have h2 := alarmList_get _ _ hm
        isplitr
        · ipureintro; exact h2.1
        iintro %hne
        iexists (kvModelSt γ L₀).rev
        unfold alarmListed
        iexists L₀
        iframe HL
        ipureintro; exact ⟨h2.2 hne, rfl⟩
      iintro !> %_
      itrivial
    isplitl []
    · ipureintro; exact Hcap
    ipureintro; rfl
  iunfold alarmCallOut at Hres
  icases Hres with (⟨%Herr, %m, #Hm, HQ, Hl⟩ | ⟨%Herr, #Hse⟩)
  · subst Herr
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    ileft
    isplitl []
    · ipureintro; rfl
    iunfold maintAlarmRecv at Hm
    icases Hm with ⟨-, %asl, %ps, #Hf, #Hps, #Hms⟩
    iexists asl, ps, m.alarms
    iframe Hf Hps HQ Hl
    unfold alarmMemberAt
    iexact Hms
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

omit client_sem in
private theorem safeAlarms_of_listed (ms : List AlarmMemC) (ps : List Loc)
    (h : ∀ m ∈ ms, m.alarm = alarmTyNoSpace) :
    ([∗list] m;q ∈ ms;ps, alarmMemberAt q m) ⊢ [∗list] p ∈ ps, safeAlarm (GF := GF) p := by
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
      · iunfold alarmMemberAt at Hf
        icases Hf with ⟨-, Hf⟩
        iunfold safeAlarm
        iexists m.alarm
        iframe Hf
        ipureintro; rw [h m (List.mem_cons_self ..)]; decide
      iapply ih ms (fun n hn => h n (List.mem_cons_of_mem _ hn))
      iexact Hs

theorem maintenance.AlarmList.wp_proof (Member : GoString → IProp GF)
    [∀ ep, Persistent (Member ep)] (H : w64 → w64 → w32 → IProp GF)
    (γ : KVNames) (svc : ∀ ep, Member ep ⊢ maintService γ H ep)
    (wp_retry : retryMaintenanceClient.Alarm.spec (GF := GF) (hG := hG))
    (wp_ContextError : ContextError.spec (GF := GF) (hG := hG)) :
    alarmListCall (maintenanceReceiver Member) := by
  intro mp ep ctx cd
  iintro %Φ ⟨#Hpkg, Hlt, #Hrec, #Hctx, #Hce⟩ HΦ
  iunfold maintenanceReceiver at Hrec
  icases Hrec with ⟨%cl, %main, #Ho, -, #Hready, #Hmain, #Hmember⟩
  ihave #Hsvc := svc ep $$ Hmember
  iunfold maintService at Hsvc
  icases Hsvc with ⟨-, -, #Hrpc⟩
  ihave #Hremote := maintenanceObjS_remote cl mp main $$ Ho
  ihave #Hconn : isEtcdConn main [ep] $$ []
  · iapply isEtcdConnG_ready cl main [ep]; iframe Hready Hmain
  wp_apply maintenance.AlarmList.wp_proofT γ wp_retry wp_ContextError mp [ep] ctx cd $$ [Hlt]
      as %resp %err ⟨Hlt, Hres⟩
  · iframe #
    iframe
    iunfold alarmReceiver
    iexists main
    iframe Hremote Hconn Hrpc
  iapply HΦ
  iframe Hlt
  icases Hres with (⟨%He, %sl, %ps, %ms, Hf, Hsl, Hms, %hns, -⟩ | %He)
  · ileft
    isplitl []
    · ipureintro; exact He
    iexists sl, ps
    iframe Hf Hsl
    iapply safeAlarms_of_listed ms ps hns
    iexact Hms
  · iright; ipureintro; exact He

end Perennial.EtcdGrove.etcd_dist_client
