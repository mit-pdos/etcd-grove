/-
Proof of the spec of the same name. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.applierV3backend__Alarm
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


theorem apply.applierV3backend.Alarm.wp_proof
    (hID : types.ID.String.spec (GF := GF) (hG := hG))
    (hAT : etcdserverpb.AlarmType.String.spec (GF := GF) (hG := hG))
    (hWLV : prometheus.GaugeVec.WithLabelValues.spec (GF := GF) (hG := hG)) :
    apply.applierV3backend.Alarm.spec (GF := GF) (hG := hG) := by
  intro E Ch p r am g rs log Pre Q Post info
  cases g
  · simp only [Bool.false_eq_true, ↓reduceIte]
    wp_start as ⟨#Hb, #Hr, HRW, Hpre⟩
    ihave Hai : (applyInit : IProp GF) $$ []
    · iapply isPkgInit_access $$ Hpkg
    icases Hai with ⟨⟨%gv, #Hgv, %Hgvl⟩, -⟩
    icases apply.mPreW_split $$ Hpre with ⟨%cr, %B, Hsw, Hcs, Hwt, Hrt, Htie, Hres, Hkv⟩
    iunfold apply.backendIs at Hb
    icases Hb with ⟨%opts, #Hopts, #Hok⟩
    iunfold apply.backendOptsOk at Hok
    icases Hok with ⟨-, -, -, -, -, -, #Hal, -⟩
    iunfold apply.isAlarmStore at Hal
    icases Hal with ⟨%Halnn, #HGet, #HAct, #HDeact, -⟩
    iunfold apply.alarmRequestIs at Hr
    icases Hr with ⟨%Hrnn, #Hact, #Halarm, #Hmid⟩
    iStructNamed Hopts
    wp_auto
    iStructNamed «$r0»
    wp_if_destruct
    · -- GET
      wp_apply HGet as %sl -
      iapply HΦ
      isplitl; rotate_left
      · first | iexact HeI | iapply applyErrIs_nil
      iapply (apply.mPostW_backend _ _ _ _ _ B cr)
      iframe
      iright
      iapply apply.csContract_pre
      iexact Hcs
    try simp only [etcdserverpb.AlarmRequest_DEACTIVATE,
      etcdserverpb.AlarmType_NONE]
    wp_if_destruct
    · -- ACTIVATE
      wp_if_destruct
      · -- NONE: nothing
        iapply HΦ
        isplitl; rotate_left
        · first | iexact HeI | iapply applyErrIs_nil
        iapply (apply.mPostW_backend _ _ _ _ _ B cr)
        iframe
        iright
        iapply apply.csContract_pre
        iexact Hcs
      wp_apply HAct $$ %am.memberID %am.alarm %B %Pre %Q %Post [$Hcs $HRW $Hwt $Hrt $Htie] as %m ⟨HPP, Hrt, Htie, Hm, HRW⟩
      · ipureintro; exact Hif
      wp_if_destruct
      · -- no alarm member
        iapply HΦ
        isplitl; rotate_left
        · first | iexact HeI | iapply applyErrIs_nil
        iapply (apply.mPostW_backend _ _ _ _ _ B cr)
        iframe
      icases Hm with (%Hn | #Hm)
      · exact absurd Hn Hif
      iunfold apply.alarmMemberIs at Hm
      icases Hm with ⟨-, %a, #Hma⟩
      ihave Hnil := ownSlice_nil (V := Loc) (GF := GF) (DFrac.own 1)
      ihave Hcap := ownSliceCap_nil (V := Loc) (GF := GF)
      wp_apply wp_slice_literal (l := [m])
      isplitr
      · ipureintro; rfl
      iintro %msl ⟨Hmsl, -⟩
      wp_auto
      wp_apply (wp_slice_append (V := Loc) slice.nil [] _ [m] (DFrac.own 1)) $$ [$Hmsl] as %sl1 -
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
      iapply HΦ
      isplitl; rotate_left
      · first | iexact HeI | iapply applyErrIs_nil
      iapply (apply.mPostW_backend _ _ _ _ _ B cr)
      iframe
    wp_if_destruct
    · -- DEACTIVATE
      wp_apply HDeact $$ %am.memberID %am.alarm %B %Pre %Q %Post [$Hcs $HRW $Hwt $Hrt $Htie] as %m ⟨HPP, Hrt, Htie, Hm, HRW⟩
      wp_if_destruct
      · -- no alarm member
        iapply HΦ
        isplitl; rotate_left
        · first | iexact HeI | iapply applyErrIs_nil
        iapply (apply.mPostW_backend _ _ _ _ _ B cr)
        iframe
      icases Hm with (%Hn | #Hm)
      · exact absurd Hn Hif
      iunfold apply.alarmMemberIs at Hm
      icases Hm with ⟨-, %a, #Hma⟩
      ihave Hnil := ownSlice_nil (V := Loc) (GF := GF) (DFrac.own 1)
      ihave Hcap := ownSliceCap_nil (V := Loc) (GF := GF)
      wp_apply wp_slice_literal (l := [m])
      isplitr
      · ipureintro; rfl
      iintro %msl ⟨Hmsl, -⟩
      wp_auto
      wp_apply (wp_slice_append (V := Loc) slice.nil [] _ [m] (DFrac.own 1)) $$ [$Hmsl] as %sl1 -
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
      iapply HΦ
      isplitl; rotate_left
      · first | iexact HeI | iapply applyErrIs_nil
      iapply (apply.mPostW_backend _ _ _ _ _ B cr)
      iframe
    · -- any other action
      iapply HΦ
      isplitl; rotate_left
      · first | iexact HeI | iapply applyErrIs_nil
      iapply (apply.mPostW_backend _ _ _ _ _ B cr)
      iframe
      iright
      iapply apply.csContract_pre
      iexact Hcs
  · -- (#98 Alarm GET) a `GET` under the rest resource: the store's `Get` clause at `rs`
    simp only [↓reduceIte]
    wp_start as ⟨#Hb, #Hr, %Hget, HRO⟩
    iunfold apply.backendIs at Hb
    icases Hb with ⟨%opts, #Hopts, #Hok⟩
    iunfold apply.backendOptsOk at Hok
    icases Hok with ⟨-, -, -, -, -, -, #Hal, -⟩
    iunfold apply.isAlarmStore at Hal
    icases Hal with ⟨%Halnn, -, -, -, #HGetRO⟩
    iunfold apply.alarmRequestIs at Hr
    icases Hr with ⟨%Hrnn, #Hact, #Halarm, #Hmid⟩
    iStructNamed Hopts
    wp_auto
    ihave %Hr0nn := typedPointsto_not_null _ _ _ $$ «$r0»
    iStructNamed «$r0»
    wp_if_destruct
    · wp_apply HGetRO $$ %am.alarm %rs [$HRO] as %sl ⟨HRO, Hsl⟩
      ispecialize HΦ $$ %«$r0_ptr» %GoInterface.nil
      iapply HΦ
      iframe HRO
      isplitr
      · ipureintro; rfl
      iunfold apply.alarmGetResp
      iunfold EtcdPb.alarmRespOwnC
      iunfold EtcdPb.alarmRespOwnP
      iexists (zero_val etcdserverpb.AlarmResponse).sizeCache', null, sl, []
      iexists { (zero_val etcdserverpb.AlarmResponse) with Alarms' := sl }
      isplitl [state sizeCache unknownFields Header Alarms]
      · iapply typedPointsto_combine _ _ _ Hr0nn
        simp only [TypedPointsto.typedPointstoDef]
        iframe
      isplitr
      · ipureintro
        exact ⟨rfl, rfl, rfl, ufWire_nil _⟩
      isplitr
      · simp only [EtcdPb.optHdr, apply.alarmGetRespC]; ipureintro; trivial
      isplitl [Hsl]
      · iexists _; iexact Hsl
      isplitr
      · simp only [apply.alarmGetRespC]; iapply BigSepL2.bigSepL2_nil.2; itrivial
      iexists (DFrac.own 1)
      simp only [apply.alarmGetRespC]
      iapply ownSlice_nil
    · exfalso
      apply Hif
      rw [Hget]; rfl

end proof

end EtcdGrove
end Perennial
