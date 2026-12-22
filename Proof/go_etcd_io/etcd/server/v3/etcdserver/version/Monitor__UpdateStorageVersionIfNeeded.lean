/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/version/Monitor__UpdateStorageVersionIfNeeded.lean` (#102 item 11 stage 2,
2026-12-22). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.version.Monitor__UpdateStorageVersionIfNeeded
public import Spec.github_com.Masterminds.semver.v3.New
public import Spec.github_com.Masterminds.semver.v3.Version__Major
public import Spec.github_com.Masterminds.semver.v3.Version__Minor
public import Spec.github_com.Masterminds.semver.v3.Version__String
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.Logger__Error

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.version.Assumptions]

set_option maxHeartbeats 1000000 in
theorem version.Monitor.UpdateStorageVersionIfNeeded.wp_proof
    (hNew : semver.New.spec (GF := GF) (hG := hG))
    (hMaj : semver.Version.Major.spec (GF := GF) (hG := hG))
    (hMin : semver.Version.Minor.spec (GF := GF) (hG := hG))
    (hStr : semver.Version.String.spec (GF := GF) (hG := hG))
    (hZS : zap.String.spec (GF := GF) (hG := hG))
    (hZE : zap.Error.spec (GF := GF) (hG := hG))
    (hI : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (hE : zap.Logger.Error.spec (GF := GF) (hG := hG)) :
    version.Monitor.UpdateStorageVersionIfNeeded.spec (GF := GF) (hG := hG) := by
  intro Tok m sv
  wp_start as ⟨#Hm, #Hsv, Htok⟩
  ihave #Hsp : isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 $$ []
  · iPkgInit
  ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  iunfold version.isMonitor at Hm
  icases Hm with ⟨%lg, #Hmf, #Hlg⟩
  iStructNamed Hmf
  iunfold version.storageServerOk at Hsv
  icases Hsv with ⟨%ty, %v, %hsv, #HGC, #HGS, #HGD, #HUS⟩
  subst hsv
  ihave #Hpver : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.version $$ []
  · iPkgInit
  ihave #Hvi : iprop(globalAddr go_etcd_io.etcd.api.v3.version.Version ↦□ go!"3.8.0-alpha.0" ∗
      (∃ o6 : GoString, globalAddr go_etcd_io.etcd.api.v3.version.V3_6 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 6) o6) ∗
      globalAddr go_etcd_io.etcd.api.v3.version.MinClusterVersion ↦□ go!"3.0.0" ∗
      (∃ o7 o8 : GoString,
        globalAddr go_etcd_io.etcd.api.v3.version.V3_7 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 7) o7 ∗ globalAddr go_etcd_io.etcd.api.v3.version.V3_8 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 8) o8) ∗
      (∃ o5 : GoString, globalAddr go_etcd_io.etcd.api.v3.version.V3_5 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 5) o5) ∗
      (∃ av : GoString, globalAddr go_etcd_io.etcd.api.v3.version.APIVersion ↦□ av)) $$ []
  · iapply isPkgInit_access $$ Hpver
  icases Hvi with ⟨#HVer, -, #HMin, -⟩
  wp_auto
  wp_apply HGC $$ Htok as %cv ⟨Htok, #Hcv⟩
  (try wp_auto)
  icases Hcv with (%hcv | ⟨%x, #Hx, %hx⟩)
  · subst hcv
    (try wp_auto)
    iapply HΦ; iexact Htok
  ihave %hcnn := typedPointsto_not_null $$ Hx
  rw [decide_eq_false hcnn]
  (try wp_auto)
  wp_apply (hStr cv DFrac.discard x) $$ [$Hsp $Hx] as -
  (try wp_auto)
  wp_if_destruct
  · iapply HΦ; iexact Htok
  wp_apply HGS $$ Htok as %p ⟨Htok, #Hp⟩
  (try wp_auto)
  icases Hp with (%hp | ⟨%y, #Hy⟩)
  · subst hp
    (try wp_auto)
    wp_apply (hMaj cv DFrac.discard x) $$ [] as -
    · iframe #
    (try wp_auto)
    wp_apply (hMin cv DFrac.discard x) $$ [] as -
    · iframe #
    (try wp_auto)
    wp_apply (hNew x.major' x.minor' (W64 0) go!"" go!"") $$ [$Hsp] as %w ⟨-, %orig, #Hw⟩
    (try wp_auto)
    ihave #HUS' := HUS $$ %x %orig %hx
    wp_apply HUS' $$ Htok as %err Htok
    (try wp_auto)
    cases err with
    | ok e =>
      (try wp_auto)
      wp_apply (hStr cv DFrac.discard x) $$ [] as -
      · iframe #
      wp_apply hZS as %f1 -
      wp_apply hZE as %f2 -
      wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field)
      isplitr
      · ipureintro; rfl
      iintro %fs ⟨-, -⟩
      (try wp_auto)
      wp_apply hE $$ []
      · iframe #
      (try wp_auto)
      iapply HΦ; iexact Htok
    | nil =>
      (try wp_auto)
      wp_apply HGD $$ Htok as %d ⟨Htok, #Hd⟩
      (try wp_auto)
      icases Hd with (%hd | ⟨%tv, %en, #Hd⟩)
      · subst hd
        (try wp_auto)
        iapply HΦ; iexact Htok
      ihave %hdnn := typedPointsto_not_null $$ Hd
      iStructNamed Hd
      rw [decide_eq_false hdnn]
      (try wp_auto)
      cases en
      · (try wp_auto)
        iapply HΦ; iexact Htok
      · (try wp_auto)
        wp_apply hZS as %f1 -
        wp_apply hZS as %f2 -
        wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field)
        isplitr
        · ipureintro; rfl
        iintro %fs ⟨-, -⟩
        (try wp_auto)
        wp_apply hI $$ []
        · iframe #
        (try wp_auto)
        iapply HΦ; iexact Htok
  ihave %hpnn := typedPointsto_not_null $$ Hy
  rw [decide_eq_false hpnn]
  (try wp_auto)
  wp_apply (hMaj p DFrac.discard y) $$ [$Hsp $Hy] as -
  (try wp_auto)
  wp_apply (hMaj cv DFrac.discard x) $$ [$Hsp $Hx] as -
  (try wp_auto)
  by_cases hM : y.major' = x.major'
  · rw [decide_eq_true hM]
    (try wp_auto)
    wp_apply (hMin p DFrac.discard y) $$ [$Hsp $Hy] as -
    (try wp_auto)
    wp_apply (hMin cv DFrac.discard x) $$ [$Hsp $Hx] as -
    (try wp_auto)
    by_cases hN : y.minor' = x.minor'
    · rw [decide_eq_true hN]
      (try wp_auto)
      iapply HΦ; iexact Htok
    · rw [decide_eq_false hN]
      (try wp_auto)
      rw [decide_eq_false hpnn]
      (try wp_auto)
      wp_apply (hStr cv DFrac.discard x) $$ [] as -
      · iframe #
      wp_apply hZS as %g1 -
      wp_apply (hStr p DFrac.discard y) $$ [] as -
      · iframe #
      wp_apply hZS as %g2 -
      wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field)
      isplitr
      · ipureintro; rfl
      iintro %gs ⟨-, -⟩
      (try wp_auto)
      wp_apply hI $$ []
      · iframe #
      (try wp_auto)
      wp_apply (hMaj cv DFrac.discard x) $$ [] as -
      · iframe #
      (try wp_auto)
      wp_apply (hMin cv DFrac.discard x) $$ [] as -
      · iframe #
      (try wp_auto)
      wp_apply (hNew x.major' x.minor' (W64 0) go!"" go!"") $$ [$Hsp] as %w ⟨-, %orig, #Hw⟩
      (try wp_auto)
      ihave #HUS' := HUS $$ %x %orig %hx
      wp_apply HUS' $$ Htok as %err Htok
      (try wp_auto)
      cases err with
      | ok e =>
        (try wp_auto)
        wp_apply (hStr cv DFrac.discard x) $$ [] as -
        · iframe #
        wp_apply hZS as %f1 -
        wp_apply hZE as %f2 -
        wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field)
        isplitr
        · ipureintro; rfl
        iintro %fs ⟨-, -⟩
        (try wp_auto)
        wp_apply hE $$ []
        · iframe #
        (try wp_auto)
        iapply HΦ; iexact Htok
      | nil =>
        (try wp_auto)
        wp_apply HGD $$ Htok as %d ⟨Htok, #Hd⟩
        (try wp_auto)
        icases Hd with (%hd | ⟨%tv, %en, #Hd⟩)
        · subst hd
          (try wp_auto)
          iapply HΦ; iexact Htok
        ihave %hdnn := typedPointsto_not_null $$ Hd
        iStructNamed Hd
        rw [decide_eq_false hdnn]
        (try wp_auto)
        cases en
        · (try wp_auto)
          iapply HΦ; iexact Htok
        · (try wp_auto)
          wp_apply hZS as %f1 -
          wp_apply hZS as %f2 -
          wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field)
          isplitr
          · ipureintro; rfl
          iintro %fs ⟨-, -⟩
          (try wp_auto)
          wp_apply hI $$ []
          · iframe #
          (try wp_auto)
          iapply HΦ; iexact Htok
  · rw [decide_eq_false hM]
    (try wp_auto)
    rw [decide_eq_false hpnn]
    (try wp_auto)
    wp_apply (hStr cv DFrac.discard x) $$ [] as -
    · iframe #
    wp_apply hZS as %g1 -
    wp_apply (hStr p DFrac.discard y) $$ [] as -
    · iframe #
    wp_apply hZS as %g2 -
    wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field)
    isplitr
    · ipureintro; rfl
    iintro %gs ⟨-, -⟩
    (try wp_auto)
    wp_apply hI $$ []
    · iframe #
    (try wp_auto)
    wp_apply (hMaj cv DFrac.discard x) $$ [] as -
    · iframe #
    (try wp_auto)
    wp_apply (hMin cv DFrac.discard x) $$ [] as -
    · iframe #
    (try wp_auto)
    wp_apply (hNew x.major' x.minor' (W64 0) go!"" go!"") $$ [$Hsp] as %w ⟨-, %orig, #Hw⟩
    (try wp_auto)
    ihave #HUS' := HUS $$ %x %orig %hx
    wp_apply HUS' $$ Htok as %err Htok
    (try wp_auto)
    cases err with
    | ok e =>
      (try wp_auto)
      wp_apply (hStr cv DFrac.discard x) $$ [] as -
      · iframe #
      wp_apply hZS as %f1 -
      wp_apply hZE as %f2 -
      wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field)
      isplitr
      · ipureintro; rfl
      iintro %fs ⟨-, -⟩
      (try wp_auto)
      wp_apply hE $$ []
      · iframe #
      (try wp_auto)
      iapply HΦ; iexact Htok
    | nil =>
      (try wp_auto)
      wp_apply HGD $$ Htok as %d ⟨Htok, #Hd⟩
      (try wp_auto)
      icases Hd with (%hd | ⟨%tv, %en, #Hd⟩)
      · subst hd
        (try wp_auto)
        iapply HΦ; iexact Htok
      ihave %hdnn := typedPointsto_not_null $$ Hd
      iStructNamed Hd
      rw [decide_eq_false hdnn]
      (try wp_auto)
      cases en
      · (try wp_auto)
        iapply HΦ; iexact Htok
      · (try wp_auto)
        wp_apply hZS as %f1 -
        wp_apply hZS as %f2 -
        wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field)
        isplitr
        · ipureintro; rfl
        iintro %fs ⟨-, -⟩
        (try wp_auto)
        wp_apply hI $$ []
        · iframe #
        (try wp_auto)
        iapply HΦ; iexact Htok

end proof

end EtcdGrove
end Perennial
