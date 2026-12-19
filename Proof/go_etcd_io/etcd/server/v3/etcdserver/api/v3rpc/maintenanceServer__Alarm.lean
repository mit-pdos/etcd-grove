/- AlarmList through the real GetAction, EtcdServer.Alarm and header.fill. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvLeaseRead
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ServerKV
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.TogRPCErrorPlain
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAlarmRequest
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAlarmResponse
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRespHeaderIntro
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvAuthAdmin
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbIrrElim
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Alarm
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.header__fill

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.maintenanceServer__Alarm

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode EtcdPb go_etcd_io.etcd.server.v3.etcdserver.api
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]


theorem v3rpc.alarmActionOk_of_decoded (r : Loc) (q : AlarmReqC) :
    alarmReqRoC (GF := GF) r q ⊢ v3rpc.alarmActionOk r q.action := by
  iintro #Hq
  iunfold alarmReqRoC at Hq
  icases Hq with ⟨%Hrn, #Hc, -⟩
  iunfold alarmReqCells, alarmReqFields at Hc
  icases Hc with ⟨#Ha, -⟩
  unfold v3rpc.alarmActionOk
  iintro %Φ !> - HΦ
  wp_method_call
  unfold etcdserverpb.AlarmRequest.GetAction.impl
  wp_auto
  rw [_root_.decide_eq_false Hrn]; wp_auto
  iapply HΦ
  ipureintro; rfl

set_option maxHeartbeats 1500000 in
theorem v3rpc.maintenanceServer.Alarm.wp_proof
    (hAlarm : EtcdServer.Alarm.spec (GF := GF) (hG := hG))
    (hFill : v3rpc.header.fill.spec (GF := GF) (hG := hG))
    (hTog : v3rpc.togRPCError.spec (GF := GF) (hG := hG)) :
    v3rpc.maintenanceServer.Alarm.spec (GF := GF) := by
  intro ms s A cid mid ctx r P
  wp_start as ⟨#Ha, #Hhdr, #Hq, HP, HR, #Hcall⟩
  iunfold alarmReqRoC at Hq
  icases Hq with ⟨%Hrn, #Hc, #Hpb, -⟩
  iunfold alarmReqCells, alarmReqFields at Hc
  isimp only [v3rpc.alarmListReq] at Hc
  icases Hc with ⟨#Hact, #Hmidr, #Halg⟩
  ihave #Hreq : apply.alarmRequestIs r v3rpc.alarmListModel $$ []
  · iunfold apply.alarmRequestIs
    isplitr
    · ipureintro; exact Hrn
    simp only [v3rpc.alarmListModel]
    isplitr
    · iexact Hact
    isplitr
    · iexact Halg
    iexact Hmidr
  ihave #Huf : apply.ufRoIs etcdserverpb.AlarmRequest r $$ []
  · iunfold apply.ufRoIs
    iexists v3rpc.alarmListReq.uf
    iapply pbMsg_ufRo _ _ _ $$ Hpb
  (try wp_auto)
  wp_apply (hAlarm s ctx r v3rpc.alarmListModel iprop(P ∗ A.revR)
    (v3rpc.alarmGetResult iprop(P ∗ A.revR))) $$ [$HP $HR] as %resp %err ⟨#He, Hres⟩
  · iframe #
  iunfold authEntryOut at Hres
  icases Hres with (⟨%he, Hres⟩ | ⟨%he, Hres⟩)
  · subst err
    iunfold v3rpc.alarmGetResult at Hres
    icases Hres with ⟨⟨HP, HR⟩, Hget⟩
    ispecialize Hget $$ %rfl
    iunfold v3rpc.alarmGetReply at Hget
    icases Hget with ⟨%Hrn', Header, ⟨%sl, #Alarms, #Hsl⟩, #HpbResp⟩
    wp_auto
    ihave %Hvn := typedPointsto_not_null _ _ _ $$ «$r0»
    iStructNamed «$r0»
    -- the header's hidden fields frozen now (its unknown fields nil), for its `hdrRoC` after `fill`
    ihave Hnil : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
    · iapply ownSlice_nil
    imod pbMsg_alloc etcdserverpb.ResponseHeader «$r0_ptr» _ _ slice.nil [] ⊤ (ufWire_nil _)
      $$ [state sizeCache unknownFields Hnil] with #Hpbh
    · iframe
    ihave Hwh : v3rpc.hdrW «$r0_ptr» $$ [ClusterId MemberId RaftTerm LeaderId]
    · iunfold v3rpc.hdrW
      isplitr
      · ipureintro; exact Hvn
      iexists _, _, _, _
      iframe
    imod (v3rpc.hdrRev_in ⊤ A.revR «$r0_ptr» _) $$ [Revision HR] with ⟨Hin, Hkeep⟩
    · iframe
    wp_apply (hFill _ s A cid mid «$r0_ptr» _) $$ [Hwh Hin] as ⟨Hfl, %r', Hout⟩
    · iframe; iframe #
    ihave ⟨HR, %dqr, Hrev, -⟩ := v3rpc.hdrRev_out A.revR «$r0_ptr» _ r' $$ [Hkeep Hout]
    · iframe
    -- the header frozen: its filled fields read-only (`hdrRoC_of_frozen`)
    iunfold v3rpc.hdrFilled at Hfl
    icases Hfl with ⟨-, %ht, %hl, Hcid, Hmid, Hrft, Hldr⟩
    ipersist Hcid; ipersist Hmid; ipersist Hrft; ipersist Hldr; ipersist Hrev
    ihave #Hhdr : EtcdPb.hdrRoC «$r0_ptr» ⟨cid, mid, r', ht, hl, []⟩ $$ []
    · iapply (EtcdPb.hdrRoC_of_frozen «$r0_ptr» _ rfl)
      isplitr
      · ipureintro; exact Hvn
      unfold EtcdPb.hdrFields
      iframe #
    ipersist Header
    (try wp_auto)
    iapply HΦ
    iframe HP HR
    ileft
    isplitr
    · ipureintro; rfl
    iexists ⟨some ⟨cid, mid, r', ht, hl, []⟩, [], []⟩
    isplitl
    · iunfold alarmRespRoC
      isplitr
      · ipureintro; exact Hrn'
      isplitl
      · iunfold alarmRespSubs
        iexists «$r0_ptr», sl, ([] : List Loc)
        iframe Header Alarms Hsl
        isplitr
        · simp only [optHdr]; iexact Hhdr
        iapply BigSepL2.bigSepL2_nil.2; iempintro
      iframe HpbResp
      ipureintro; exact ufWire_nil _
    ipureintro; rfl
  · iunfold v3rpc.alarmGetResult at Hres
    icases Hres with ⟨⟨HP, HR⟩, -⟩
    rcases err with ei | _
    · wp_auto
      ihave #Herr := v3rpc.srvErrIs_of_applyErrIs _ he.2 $$ He
      wp_apply (v3rpc.togRPCError_plain hTog) $$ [] as %e ⟨%hne, #Hsafe⟩
      · iframe #
      (try wp_auto)
      iapply HΦ
      iframe HP HR
      iright; iframe Hsafe
      ipureintro; exact ⟨rfl, hne⟩
    · exact (he.2 rfl).elim

end proof
end EtcdGrove
end Perennial
