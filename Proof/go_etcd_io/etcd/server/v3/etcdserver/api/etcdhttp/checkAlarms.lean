/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/etcdhttp/checkAlarms.lean`.
Lean-first (#102 item 9, 2026-12-22).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.checkAlarms
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmType__String
public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmMember__String
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.go_uber_org.zap.Logger__Debug
public import Spec.go_uber_org.zap.String

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

attribute [-instance] pure_wp_slice_for_range in
theorem etcdhttp.checkAlarms.wp_proof
    (hAT : etcdserverpb.AlarmType.String.spec (GF := GF) (hG := hG))
    (hAM : AlarmMember.String.spec (GF := GF) (hG := hG))
    (hStr : zap.String.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hDebug : zap.Logger.Debug.spec (GF := GF) (hG := hG)) :
    etcdhttp.checkAlarms.spec (GF := GF) (hG := hG) := by
  intro lg s em m dq P
  wp_start as ⟨#Hlg, #HA, Hem⟩
  ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Hpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  wp_auto
  iunfold etcdhttp.srvAlarmsP at HA
  wp_apply HA as %sl ⟨%ps, %l, Hsl, #Hps, %hP⟩
  icases BigSepL2.bigSepL2_length $$ Hps with %hlen
  wp_apply (etcdhttp.wp_slice_for_range (V := Loc) _ sl ps (DFrac.own 1) _
    (fun i => iprop(∃ (x : Loc) (r : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Health),
      "v" ∷ v_ptr ↦ x ∗ "res0" ∷ «$res0_ptr» ↦ r ∗ "lg" ∷ lg_ptr ↦ lg ∗ "excludedAlarms" ∷ excludedAlarms_ptr ↦ em ∗
      "h" ∷ h_ptr ↦ (⟨go!"true", go!""⟩ : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Health) ∗ "Hem" ∷ em ↦${dq} m ∗
      "HΦ" ∷ (∀ (h : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Health) (l : AlarmSet), (em ↦${dq} m ∗
        ⌜P l ∧ ((h = ⟨go!"true", go!""⟩ ∧ (m = ∅ → l = [])) ∨
          ∃ x ∈ l, h = ⟨go!"false", etcdhttp.alarmReason x.2⟩)⌝) -∗ Φ #h) ∗
      "%Hno" ∷ ⌜m = ∅ → i = 0⌝))) $$ Hsl [v «$res0» lg excludedAlarms h Hem HΦ]
  · iexists _, _
    iframe
    ipureintro; intro _; rfl
  · imodintro
    iintro %i %p %hp HP
    iNamed HP
    obtain ⟨x, hx⟩ : ∃ x, l[i]? = some x :=
      ⟨_, List.getElem?_eq_getElem (hlen ▸ (List.getElem?_eq_some_iff.1 hp).1)⟩
    ihave #Hm := BigSepL2.bigSepL2_lookup hp hx $$ Hps
    iunfold alarmMemAt at Hm
    ihave #Hm' := Hm
    iunfold EtcdPb.alarmMemRoC at Hm'
    icases Hm' with ⟨%Hpn, #Hc, -⟩
    iunfold EtcdPb.alarmMemCells at Hc
    iunfold EtcdPb.alarmMemFields at Hc
    icases Hc with ⟨-, #Hal⟩
    simp only [alarmMemOf]
    wp_auto
    wp_apply hAT $$ [] as %nm -
    · iframe #
    wp_apply (wp_map_lookup2 (K := GoString) (V := Unit) go.string) $$ Hem as Hem
    cases hk : m !! nm with
    | some u =>
      -- the alarm is excluded
      simp only [Option.isSome_some]
      wp_auto
      wp_apply (hAM p _) $$ [] as %str -
      · iframe #
      wp_apply hStr as %fd -
      wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field)
      isplitr
      · ipureintro; rfl
      iintro %fsl -
      wp_auto
      wp_apply hDebug lg _ _ $$ []
      · iframe #
      ileft
      isplitr
      · ipureintro; simp
      iexists _, _
      iframe
      ipureintro
      intro hm; subst hm; simp at hk
    | none =>
      simp only [Option.isSome_none]
      wp_auto
      have hmem := List.mem_of_getElem? hx
      wp_if_destruct
      · wp_apply (hAM p _) $$ [] as %str -
        · iframe #
        wp_apply hStr as %fd -
        wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field)
        isplitr
        · ipureintro; rfl
        iintro %fsl -
        wp_auto
        wp_apply hWarn lg _ _ $$ []
        · iframe #
        iright
        iexists _
        isplitr
        · ipureintro; rfl
        wp_auto
        iapply HΦ $$ %_ %l
        iframe Hem
        ipureintro
        refine ⟨hP, Or.inr ⟨x, hmem, ?_⟩⟩
        simp_all [etcdhttp.alarmReason]
      wp_if_destruct
      all_goals
        wp_apply (hAM p _) $$ [] as %str -
        · iframe #
        wp_apply hStr as %fd -
        wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field)
        isplitr
        · ipureintro; rfl
        iintro %fsl -
        wp_auto
        wp_apply hWarn lg _ _ $$ []
        · iframe #
        iright
        iexists _
        isplitr
        · ipureintro; rfl
        wp_auto
        iapply HΦ $$ %_ %l
        iframe Hem
        ipureintro
        refine ⟨hP, Or.inr ⟨x, hmem, ?_⟩⟩
        simp_all [etcdhttp.alarmReason]
  iintro HP
  iNamed HP
  wp_auto
  iapply HΦ $$ %_ %l
  iframe Hem
  ipureintro
  refine ⟨hP, Or.inl ⟨rfl, fun hm => ?_⟩⟩
  exact List.length_eq_zero_iff.1 (hlen ▸ Hno hm)

end proof

end EtcdGrove
end Perennial
