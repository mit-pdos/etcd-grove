/-
Proof of the spec of the same name. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.applierV3backend__Alarm
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbAlarmResponse
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.ID__String
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmType__String
public import Spec.github_com.prometheus.client_golang.prometheus.GaugeVec__WithLabelValues
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.BackendLemmas2
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.WriteLemmas

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.apply go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]


/-- The no-lock side's fact, weakened. -/
theorem alarm_pp_mono (Pre Post : IProp GF) {φ ψ : Prop} (h : φ → ψ) :
    iprop(Post ∨ (Pre ∗ ⌜φ⌝)) ⊢ iprop(Post ∨ (Pre ∗ ⌜ψ⌝)) := by
  iintro (HP | ⟨HP, %hφ⟩)
  · ileft; iexact HP
  · iright; iframe HP; ipureintro; exact h hφ

/-- **An alarm reply built over a slice of frozen members** (`&pb.AlarmResponse{Alarms: sl}`). -/
theorem alarmReply_own (l : Loc) (v : etcdserverpb.AlarmResponse) (sl : GoSlice) (ds : DFrac) (ps : List Loc)
    (ks : List EtcdPb.AlarmMemC) (hv : v = { (zero_val etcdserverpb.AlarmResponse) with Alarms' := sl }) :
    l ↦ v ∗ sl ↦*{ds} ps ∗ ([∗list] p;k ∈ ps;ks, EtcdPb.alarmMemRoC p k) ⊢
      EtcdPb.alarmRespOwnC (GF := GF) l ⟨none, ks, []⟩ := by
  subst hv
  iintro ⟨Hl, Hsl, Hps⟩
  iunfold EtcdPb.alarmRespOwnC
  iunfold EtcdPb.alarmRespOwnP
  iexists (zero_val etcdserverpb.AlarmResponse).sizeCache', null, sl, ps
  iexists { (zero_val etcdserverpb.AlarmResponse) with Alarms' := sl }
  iframe Hl
  isplitr
  · ipureintro
    exact ⟨rfl, rfl, rfl, ufWire_nil _⟩
  isplitr
  · simp only [EtcdPb.optHdr]; ipureintro; trivial
  isplitl [Hsl]
  · iexists _; iexact Hsl
  isplitl [Hps]
  · iexact Hps
  iexists (DFrac.own 1)
  iapply ownSlice_nil

theorem apply.applierV3backend.Alarm.wp_proof
    (hID : types.ID.String.spec (GF := GF) (hG := hG))
    (hAT : etcdserverpb.AlarmType.String.spec (GF := GF) (hG := hG))
    (hWLV : prometheus.GaugeVec.WithLabelValues.spec (GF := GF) (hG := hG)) :
    apply.applierV3backend.Alarm.spec (GF := GF) (hG := hG) := by
  intro E Ch p r am rs S log Pre Q Post info
  wp_start as ⟨#Hb, #Hr, HRO, ⟨%Hok, %HN, %Hbk⟩, Hpre⟩
  rw [apply.restAlarm_tie am rs S Hbk]
  ihave Hai : (applyInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hai with ⟨⟨%gv, #Hgv, %Hgvl⟩, -⟩
  icases apply.mPreV_split $$ Hpre with ⟨%cr, %B, Hsw, Hcs, Hwt, Hrt, Htie, Hres, Hkv⟩
  simp only [apply.cPreC, ↓reduceIte]
  icases Hcs with ⟨HPre, Hrun, Hcl⟩
  iunfold apply.backendIs at Hb
  icases Hb with ⟨%opts, #Hopts, #Hok⟩
  iunfold apply.backendOptsOk at Hok
  icases Hok with ⟨-, -, -, -, -, -, #Hal, -⟩
  iunfold apply.isAlarmStore at Hal
  icases Hal with ⟨%Halnn, #HGet, #HAct, #HDeact⟩
  iunfold apply.alarmRequestIs at Hr
  icases Hr with ⟨%Hrnn, #Hact, #Halarm, #Hmid⟩
  iStructNamed Hopts
  wp_auto
  ihave %Hr0nn := typedPointsto_not_null _ _ _ $$ «$r0»
  iStructNamed «$r0»
  wp_if_destruct
  · -- GET
    have Hg0 : am.action = apply.alarmActGet := Hif.trans rfl
    have hS : alarmReqApply S am = S := alarmReqApply_other S am (by rw [Hg0]; decide) (by rw [Hg0]; decide)
    wp_apply HGet $$ %am.alarm %rs %S [$HRO] as %sl ⟨HRO, %ps, %ks, Hsl, Hks, %Hp⟩
    · ipureintro; exact ⟨HN, Hbk⟩
    ihave HPP : iprop(Post ∨ (Pre ∗ ⌜apply.restAlarmSet rs (alarmReqApply S am) = rs⌝)) $$ [HPre]
    · iright
      isplitl [HPre]
      · iexact HPre
      ipureintro; rw [hS, apply.restAlarmSet_self rs S Hbk]
    ihave Hresp : apply.alarmReplyIs am S «$r0_ptr» $$ [state sizeCache unknownFields Header Alarms Hsl Hks]
    · iunfold apply.alarmReplyIs
      iexists ks
      isplitr
      · ipureintro; unfold apply.alarmReplyOf; rw [if_pos Hg0]; exact Hp
      iapply alarmReply_own _ _ sl _ ps ks rfl
      iframe Hsl Hks
      iapply typedPointsto_combine _ _ _ Hr0nn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    ihave ⟨HmF, Hrt⟩ := apply.mPostWF_backend E _ log Pre Post _ B cr $$ [$Hsw $Htie $Hkv $HPP $Hrt]
    iapply HΦ
    iframe HmF Hrt Hresp
    isplitr
    · ipureintro; rfl
    rw [hS, apply.restAlarmSet_self rs S Hbk]; iexact HRO
  have Hna0 : am.action ≠ apply.alarmActGet := fun h => Hif (by rw [h] <;> rfl)
  try simp only [etcdserverpb.AlarmRequest_DEACTIVATE,
    etcdserverpb.AlarmType_NONE]
  wp_if_destruct
  · -- ACTIVATE of NOSPACE
    have Hact1 : am.action = alarmActActivate := Hif.trans rfl
    have Hns : am.alarm = alarmTyNoSpace := by
      rcases Hok with h | h | h
      · exact absurd h Hna0
      · exact h.2
      · rw [Hact1] at h; exact absurd h (by decide)
    have hS : alarmReqApply S am = alarmRaise S (am.memberID, am.alarm) :=
      alarmReqApply_act S am Hact1 (by rw [Hns]; decide)
    wp_if_destruct
    · exfalso; rw [Hns] at Hif; exact absurd Hif (by decide)
    wp_apply HAct $$ %am.memberID %am.alarm %B %Pre %Q %Post %rs %S [$HPre $Hrun Hcl $HRO $Hwt $Hrt $Htie] as %m ⟨HPP, Hrt, Htie, #Hm, #Hmk, HRO⟩
    · isplitr
      · ipureintro; exact Hns
      isplitl
      · iunfold apply.alarmCl at Hcl; rw [apply.restAlarm_tie am rs S Hbk, hS]; iexact Hcl
      ipureintro; exact Hbk
    iunfold apply.alarmMemberIs at Hm
    icases Hm with ⟨%Hmnn, %a, #Hma⟩
    wp_if_destruct
    · exact absurd (by first | rfl | assumption | exact Hif) Hmnn
    ihave Hnil := ownSlice_nil (V := Loc) (GF := GF) (DFrac.own 1)
    ihave Hcap := ownSliceCap_nil (V := Loc) (GF := GF)
    wp_apply wp_slice_literal (l := [m])
    isplitr
    · ipureintro; rfl
    iintro %msl ⟨Hmsl, -⟩
    wp_auto
    wp_apply (wp_slice_append (V := Loc) slice.nil [] _ [m] (DFrac.own 1)) $$ [$Hmsl] as %sl1 ⟨Hsl1, -, -⟩
    · iframe #
    wp_apply hID as %s1 %Hs1
    (try wp_auto)
    wp_apply hAT as %s2 %Hs2
    wp_apply wp_slice_literal (l := [s1, s2])
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hlsl, -⟩
    wp_auto
    wp_apply Hgvl.1 _ _ _ $$ [Hlsl] as %g ⟨%gi, %Hg, #Hgs, -⟩
    · iframe #; iframe Hlsl; ipureintro
      exact (prometheus.labelValuesOk_two _ _ _ _ (utf8Valid_of_ascii _ (Hs1 ▸ types.idStr_ascii _))
        (utf8Valid_of_ascii _ Hs2))
    subst Hg
    iunfold go_etcd_io.etcd.server.v3.storage.mvcc.gaugeSpec at Hgs
    icases Hgs with ⟨#HInc, -⟩
    wp_auto
    wp_apply HInc
    ihave HPP := alarm_pp_mono Pre Post (ψ := apply.restAlarmSet rs (alarmReqApply S am) = rs) (fun h => by rw [hS, alarmRaise_of_mem _ _ h, apply.restAlarmSet_self rs S Hbk]) $$ HPP
    ihave Hresp : apply.alarmReplyIs am S «$r0_ptr» $$ [state sizeCache unknownFields Header Alarms Hsl1]
    · iunfold apply.alarmReplyIs
      iexists [alarmMemOf (am.memberID, am.alarm)]
      isplitr
      · ipureintro; unfold apply.alarmReplyOf; rw [if_neg Hna0, if_pos Hact1]; exact List.Perm.refl _
      iapply alarmReply_own _ _ sl1 _ ([] ++ [m]) _ rfl
      iframe Hsl1
      isplitl
      · iapply typedPointsto_combine _ _ _ Hr0nn
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      · simp only [List.nil_append]
        iapply (BigSepL2.bigSepL2_singleton (PROP := IProp GF)
          (Φ := fun _ (p : Loc) (k : EtcdPb.AlarmMemC) => EtcdPb.alarmMemRoC (GF := GF) p k)).2
        iexact Hmk
    ihave ⟨HmF, Hrt⟩ := apply.mPostWF_backend E _ log Pre Post _ B cr $$ [$Hsw $Htie $Hkv $HPP $Hrt]
    iapply HΦ
    iframe HmF Hrt Hresp
    isplitr
    · ipureintro; rfl
    rw [hS]; iexact HRO
  have Hna1 : am.action ≠ alarmActActivate := Hif
  wp_if_destruct
  · -- DEACTIVATE
    have Hde : am.action = alarmActDeactivate := Hif.trans rfl
    have hS : alarmReqApply S am = alarmClear S (am.memberID, am.alarm) := alarmReqApply_deact S am Hde
    wp_apply HDeact $$ %am.memberID %am.alarm %B %Pre %Q %Post %rs %S [$HPre $Hrun Hcl $HRO $Hwt $Hrt $Htie] as %m ⟨HPP, Hrt, Htie, Hm, HRO⟩
    · isplitl
      · iunfold apply.alarmCl at Hcl; rw [apply.restAlarm_tie am rs S Hbk, hS]; iexact Hcl
      ipureintro; exact Hbk
    ihave HPP := alarm_pp_mono Pre Post (ψ := apply.restAlarmSet rs (alarmReqApply S am) = rs) (fun h => by rw [hS, alarmClear_of_not_mem _ _ h, apply.restAlarmSet_self rs S Hbk]) $$ HPP
    icases Hm with (%Hn | ⟨%Hin, #Hm, #Hmk⟩)
    · -- the alarm was not raised: no member
      obtain ⟨rfl, Hni⟩ := Hn
      wp_if_destruct
      · ihave Hresp : apply.alarmReplyIs am S «$r0_ptr» $$ [state sizeCache unknownFields Header Alarms]
        · iunfold apply.alarmReplyIs
          iexists []
          isplitr
          · ipureintro; unfold apply.alarmReplyOf; rw [if_neg Hna0, if_neg Hna1, if_neg Hni]; exact List.Perm.refl _
          iapply alarmReply_own _ _ slice.nil DFrac.discard [] _ rfl
          isplitl
          · iapply typedPointsto_combine _ _ _ Hr0nn
            simp only [TypedPointsto.typedPointstoDef]
            iframe
          isplitl
          · iapply ownSlice_nil
          · iapply BigSepL2.bigSepL2_nil.2; itrivial
        ihave ⟨HmF, Hrt⟩ := apply.mPostWF_backend E _ log Pre Post _ B cr $$ [$Hsw $Htie $Hkv $HPP $Hrt]
        iapply HΦ
        iframe HmF Hrt Hresp
        isplitr
        · ipureintro; rfl
        rw [hS]; iexact HRO
      · exact absurd rfl Hif
    iunfold apply.alarmMemberIs at Hm
    icases Hm with ⟨%Hmnn, %a, #Hma⟩
    wp_if_destruct
    · exact absurd (by first | rfl | assumption | exact Hif) Hmnn
    ihave Hnil := ownSlice_nil (V := Loc) (GF := GF) (DFrac.own 1)
    ihave Hcap := ownSliceCap_nil (V := Loc) (GF := GF)
    wp_apply wp_slice_literal (l := [m])
    isplitr
    · ipureintro; rfl
    iintro %msl ⟨Hmsl, -⟩
    wp_auto
    wp_apply (wp_slice_append (V := Loc) slice.nil [] _ [m] (DFrac.own 1)) $$ [$Hmsl] as %sl1 ⟨Hsl1, -, -⟩
    · iframe #
    wp_apply hID as %s1 %Hs1
    (try wp_auto)
    wp_apply hAT as %s2 %Hs2
    wp_apply wp_slice_literal (l := [s1, s2])
    isplitr
    · ipureintro; rfl
    iintro %lsl ⟨Hlsl, -⟩
    wp_auto
    wp_apply Hgvl.1 _ _ _ $$ [Hlsl] as %g ⟨%gi, %Hg, #Hgs, -⟩
    · iframe #; iframe Hlsl; ipureintro
      exact (prometheus.labelValuesOk_two _ _ _ _ (utf8Valid_of_ascii _ (Hs1 ▸ types.idStr_ascii _))
        (utf8Valid_of_ascii _ Hs2))
    subst Hg
    iunfold go_etcd_io.etcd.server.v3.storage.mvcc.gaugeSpec at Hgs
    icases Hgs with ⟨-, #HDec, -⟩
    wp_auto
    wp_apply HDec
    ihave Hresp : apply.alarmReplyIs am S «$r0_ptr» $$ [state sizeCache unknownFields Header Alarms Hsl1]
    · iunfold apply.alarmReplyIs
      iexists [alarmMemOf (am.memberID, am.alarm)]
      isplitr
      · ipureintro; unfold apply.alarmReplyOf; rw [if_neg Hna0, if_neg Hna1, if_pos Hin]; exact List.Perm.refl _
      iapply alarmReply_own _ _ sl1 _ ([] ++ [m]) _ rfl
      iframe Hsl1
      isplitl
      · iapply typedPointsto_combine _ _ _ Hr0nn
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      · simp only [List.nil_append]
        iapply (BigSepL2.bigSepL2_singleton (PROP := IProp GF)
          (Φ := fun _ (p : Loc) (k : EtcdPb.AlarmMemC) => EtcdPb.alarmMemRoC (GF := GF) p k)).2
        iexact Hmk
    ihave ⟨HmF, Hrt⟩ := apply.mPostWF_backend E _ log Pre Post _ B cr $$ [$Hsw $Htie $Hkv $HPP $Hrt]
    iapply HΦ
    iframe HmF Hrt Hresp
    isplitr
    · ipureintro; rfl
    rw [hS]; iexact HRO
  · -- no other action is admitted
    have Hna2 : am.action ≠ alarmActDeactivate := Hif
    exfalso
    rcases Hok with h | h | h
    · exact Hna0 h
    · exact Hna1 h.1
    · exact Hna2 h

end proof

end EtcdGrove
end Perennial
