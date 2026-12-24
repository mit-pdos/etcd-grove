/- The probe monitor retains the selected status even if the id is removed
and later added again. It owns no right to close its stop channel. -/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.addPeerToProber
public import Spec.github_com.xiang90.probing.Status
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Duration
public import Spec.go_uber_org.zap.String
public import Perennial.Spec.time.After
public import Perennial.Spec.time.Duration__Seconds
public import Proof.k8s_io.apiserver.pkg.storage.etcd3.LoopSelect

@[expose] public section

set_option linter.unusedSectionVars false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.api

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : rafthttp.Assumptions]

abbrev rafthttp.monitorProbingStatus.spec : Prop :=
  ∀ (lg s : Loc) (id name : GoString) (h : Loc) (short long : w64),
    utf8Valid id → prometheus.histVecOk (GF := GF) h [go!"To"] →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp ∗
      zapLoggerOrNil lg ∗ probing.observed s ∗
      globalAddr rafthttp.statusErrorInterval ↦□ short ∗
      globalAddr rafthttp.statusMonitoringInterval ↦□ long }}
    (App (App (App (App (App (Val (@! rafthttp.monitorProbingStatus)) (Val #lg))
      (Val #(interface.mkOk (go.PointerType github_com.xiang90.probing.status.ty) #s)))
      (Val #id)) (Val #name)) (Val #h))
  {{ RET #(); True }}

theorem rafthttp.monitorProbingStatus.wp_proof
    (hAfter : time.After.spec (GF := GF) (hG := hG))
    (hSeconds : time.Duration.Seconds.spec (GF := GF) (hG := hG))
    (hStop : probing.status.StopNotify.spec (GF := GF) (hG := hG))
    (hHealth : probing.status.Health.spec (GF := GF) (hG := hG))
    (hErr : probing.status.Err.spec (GF := GF) (hG := hG))
    (hSrtt : probing.status.SRTT.spec (GF := GF) (hG := hG))
    (hDiff : probing.status.ClockDiff.spec (GF := GF) (hG := hG))
    (hString : zap.String.spec (GF := GF) (hG := hG))
    (hDuration : zap.Duration.spec (GF := GF) (hG := hG))
    (hError : zap.Error.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG)) :
    rafthttp.monitorProbingStatus.spec (GF := GF) (hG := hG) := by
  intro lg s id name h short long hid hh
  wp_start as ⟨#Hlg, #Hs, #Hshort, #Hlong⟩
  ihave #Pt : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  ihave #Pz : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Pp : isPkgInit (PROP := IProp GF) pkg_id.github_com.xiang90.probing $$ []
  · iPkgInit
  ihave #Pm : isPkgInitSome (PROP := IProp GF) pkg_id.github_com.prometheus.client_golang.prometheus $$ []
  · iPkgInit
  wp_auto
  ipersist lg
  ipersist id
  ipersist roundTripperName
  ipersist rttSecProm
  ipersist s
  ihave HI : iprop(∃ i : w64, "interval" ∷ interval_ptr ↦ i) $$ [interval]
  · iexists _; simp only [named]; iframe
  wp_for HI
  wp_apply (lc := 2) (time.After.spec_pkgInit hAfter _) as %ach %γach #Hbag
  wp_apply hStop s $$ [$Hs] as %sc ⟨%γs, #Hbc⟩
  wp_apply_core (k8s.wp_select_bag_stop ach γach sc γs iprop(True)) $$ Hbag Hbc [$Hlc1 $Hlc2]
  isplit
  · iintro %t
    wp_auto
    wp_apply hHealth s $$ [$Hs] as %ok -
    cases ok <;> wp_auto
    all_goals try wp_if_destruct
    all_goals try
      ihave #Hlogger := zapLoggerOrNil_ok lg (by assumption) $$ Hlg
      wp_apply hString as %f1 -
      wp_apply hString as %f2 -
      wp_apply hSrtt s $$ [$Hs] as %rtt -
      wp_apply hDuration as %f3 -
      wp_apply hErr s $$ [$Hs] as %e -
      wp_apply hError as %f4 -
      wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1, f2, f3, f4]
      isplitr
      · ipureintro; rfl
      iintro %fsl ⟨-, -⟩
      try wp_auto
      wp_apply hWarn lg _ _ $$ []
      · iframe #
      try wp_auto
    all_goals
      wp_apply hDiff s $$ [$Hs] as %diff -
      wp_if_destruct
    all_goals try wp_if_destruct
    all_goals try
      ihave #Hlogger := zapLoggerOrNil_ok lg (by assumption) $$ Hlg
      wp_apply hString as %f1 -
      wp_apply hString as %f2 -
      wp_apply hDiff s $$ [$Hs] as %diff2 -
      wp_apply hDuration as %fc -
      wp_apply hSrtt s $$ [$Hs] as %rtt -
      wp_apply hDuration as %f3 -
      wp_apply hErr s $$ [$Hs] as %e -
      wp_apply hError as %f4 -
      wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f1, f2, fc, f3, f4]
      isplitr
      · ipureintro; rfl
      iintro %fsl ⟨-, -⟩
      try wp_auto
      wp_apply hWarn lg _ _ $$ []
      · iframe #
      try wp_auto
    all_goals
      wp_apply hSrtt s $$ [$Hs] as %rttFinal -
      wp_apply hSeconds as %fs -
      wp_apply wp_slice_literal (V := GoString) [id]
      isplitr
      · ipureintro; rfl
      iintro %lsl ⟨Hlsl, -⟩
      try wp_auto
      wp_apply (hh _ [id] _) $$ [Hlsl] as %met ⟨%mi, %hme, #Hmet, -⟩
      · iframe; iframe #
        ipureintro
        refine ⟨by simp, fun v hv => ?_⟩
        simp only [List.mem_singleton] at hv
        subst hv; exact hid
      subst hme
      iunfold prometheus.observerSpec at Hmet
      wp_apply Hmet
      try wp_auto
      wp_for_post
      iframe HΦ
      iexists _
      iframe
  · wp_auto
    wp_for_post
    try wp_auto
    iapply HΦ
    itrivial

end proof
end Perennial.EtcdGrove
