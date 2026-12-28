/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/version/Monitor__decideClusterVersion.lean` (#102 item 11, 2026-12-22). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.version.Monitor__decideClusterVersion
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.version.Monitor__membersMinimalServerVersion
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.version.DowngradeInfo__GetTargetVersion
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.version.isValidDowngrade
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.version.IsValidClusterVersionChange
public import Spec.github_com.Masterminds.semver.v3.MustParse
public import Spec.github_com.Masterminds.semver.v3.Version__LessThan
public import Spec.github_com.Masterminds.semver.v3.Version__Equal
public import Spec.github_com.Masterminds.semver.v3.Version__String
public import Spec.go_uber_org.zap.String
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

theorem version.Monitor.decideClusterVersion.wp_proof
    (hMMS : version.Monitor.membersMinimalServerVersion.spec (GF := GF) (hG := hG))
    (hGT : version.DowngradeInfo.GetTargetVersion.spec (GF := GF) (hG := hG))
    (hVD : version.isValidDowngrade.spec (GF := GF) (hG := hG))
    (hIV : version.IsValidClusterVersionChange.spec (GF := GF) (hG := hG))
    (hMP : semver.MustParse.spec (GF := GF) (hG := hG))
    (hLt : semver.Version.LessThan.spec (GF := GF) (hG := hG))
    (hEq : semver.Version.Equal.spec (GF := GF) (hG := hG))
    (hStr : semver.Version.String.spec (GF := GF) (hG := hG))
    (hZS : zap.String.spec (GF := GF) (hG := hG))
    (hE : zap.Logger.Error.spec (GF := GF) (hG := hG)) :
    version.Monitor.decideClusterVersion.spec (GF := GF) (hG := hG) := by
  intro Tok m sv
  wp_start as ⟨#Hm, #Hsv, Htok⟩
  ihave #Hsp : isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 $$ []
  · iPkgInit
  ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Perr : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
  · iPkgInit
  ihave #Hm' := Hm
  iunfold version.isMonitor at Hm'
  icases Hm' with ⟨%lg, #Hmf, #Hlg⟩
  iStructNamed Hmf
  ihave #Hsv' := Hsv
  iunfold version.monitorServerOk at Hsv'
  icases Hsv' with ⟨%ty, %v, %hsv, #HGC, #HGD, -, -⟩
  subst hsv
  ihave #Hpver : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.version $$ []
  · iPkgInit
  ihave #Hvi : iprop(globalAddr go_etcd_io.etcd.api.v3.version.Version ↦□ go!"3.8.0-alpha.0" ∗
      (∃ o6 : GoString, globalAddr go_etcd_io.etcd.api.v3.version.V3_6 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 6) o6) ∗
      globalAddr go_etcd_io.etcd.api.v3.version.MinClusterVersion ↦□ go!"3.0.0" ∗
      (∃ o7 o8 : GoString,
        globalAddr go_etcd_io.etcd.api.v3.version.V3_7 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 7) o7 ∗ globalAddr go_etcd_io.etcd.api.v3.version.V3_8 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 8) o8) ∗
      (∃ o5 : GoString, globalAddr go_etcd_io.etcd.api.v3.version.V3_5 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 5) o5) ∗
      (∃ av : GoString, globalAddr go_etcd_io.etcd.api.v3.version.APIVersion ↦□ av) ∗
      (∃ gs : GoString, globalAddr go_etcd_io.etcd.api.v3.version.GitSHA ↦□ gs)) $$ []
  · iapply isPkgInit_access $$ Hpver
  icases Hvi with ⟨-, -, #HMin, -⟩
  wp_auto
  wp_apply HGC $$ Htok as %cv ⟨Htok, #Hcv⟩
  (try wp_auto)
  wp_apply (hMMS Tok m _) $$ [$Hm $Hsv $Htok] as %mv ⟨Htok, #Hmv⟩
  (try wp_auto)
  icases Hcv with (%hcv | ⟨%xc, #Hxc, -⟩)
  · subst hcv
    (try wp_auto)
    icases Hmv with (%hmv | ⟨%xm, #Hxm, %hxm⟩)
    · subst hmv
      (try wp_auto)
      wp_apply (hMP _) $$ [$Hsp] as %r Hr
      icases Hr with (⟨%w, %xw, %hr, #Hw, %hxw⟩ | %hn)
      · obtain ⟨rfl, hw⟩ := hr
        (try wp_auto)
        iapply HΦ
        iframe Htok
        iright; iexists xw; iframe Hw
        ipureintro; exact version.mmAtMost_min hxw
      · exact absurd (by decide : apply.semverValid go!"3.0.0") (apply.not_semverValid_of_parse hn.1)
    · ihave %hmnn := typedPointsto_not_null $$ Hxm
      rw [decide_eq_false hmnn]
      (try wp_auto)
      iapply HΦ
      iframe Htok
      iright; iexists xm; iframe Hxm; ipureintro; exact hxm
  ihave %hcnn := typedPointsto_not_null $$ Hxc
  rw [decide_eq_false hcnn]
  (try wp_auto)
  icases Hmv with (%hmv | ⟨%xm, #Hxm, %hxm⟩)
  · subst hmv
    (try wp_auto)
    iapply HΦ
    iframe Htok
    ileft; ipureintro; rfl
  ihave %hmnn := typedPointsto_not_null $$ Hxm
  rw [decide_eq_false hmnn]
  (try wp_auto)
  wp_apply HGD $$ Htok as %d ⟨Htok, #Hd⟩
  (try wp_auto)
  icases Hd with (%hd | ⟨%tv, %en, #Hd, %hen⟩)
  · subst hd
    (try wp_auto)
    wp_apply (hLt cv mv DFrac.discard DFrac.discard xc xm) $$ [$Hsp $Hxc $Hxm] as ⟨-, -⟩
    by_cases hlt : semver.lessThan xc xm
    · rw [decide_eq_true hlt]
      (try wp_auto)
      wp_apply (hIV cv mv DFrac.discard DFrac.discard xc xm) $$ [$Hxc $Hxm] as %b -
      cases b with
      | true =>
        (try wp_auto)
        iapply HΦ
        iframe Htok
        iright; iexists xm; iframe Hxm; ipureintro; exact hxm
      | false =>
        (try wp_auto)
        iapply HΦ
        iframe Htok
        ileft; ipureintro; rfl
    · rw [decide_eq_false hlt]
      (try wp_auto)
      iapply HΦ
      iframe Htok
      ileft; ipureintro; rfl
  ihave %hdnn := typedPointsto_not_null $$ Hd
  rw [decide_eq_false hdnn]
  ihave #Hdf := Hd
  iStructNamed Hdf
  (try wp_auto)
  cases en with
  | false =>
    (try wp_auto)
    wp_apply (hLt cv mv DFrac.discard DFrac.discard xc xm) $$ [$Hsp $Hxc $Hxm] as ⟨-, -⟩
    by_cases hlt : semver.lessThan xc xm
    · rw [decide_eq_true hlt]
      (try wp_auto)
      wp_apply (hIV cv mv DFrac.discard DFrac.discard xc xm) $$ [$Hxc $Hxm] as %b -
      cases b with
      | true =>
        (try wp_auto)
        iapply HΦ
        iframe Htok
        iright; iexists xm; iframe Hxm; ipureintro; exact hxm
      | false =>
        (try wp_auto)
        iapply HΦ
        iframe Htok
        ileft; ipureintro; rfl
    · rw [decide_eq_false hlt]
      (try wp_auto)
      iapply HΦ
      iframe Htok
      ileft; ipureintro; rfl
  | true =>
    obtain ⟨xt, hxt, hmt⟩ := version.dgRecOk.target hen rfl
    (try wp_auto)
    wp_apply (hGT d tv true xt hxt) $$ [$Hd] as %t1 ⟨-, #Ht1⟩
    (try wp_auto)
    wp_apply (hEq t1 cv DFrac.discard DFrac.discard xt xc) $$ [$Hsp $Ht1 $Hxc] as %beq ⟨-, -, -⟩
    cases beq with
    | true =>
      (try wp_auto)
      iapply HΦ
      iframe Htok
      ileft; ipureintro; rfl
    | false =>
    (try wp_auto)
    wp_apply (hGT d tv true xt hxt) $$ [$Hd] as %t2 ⟨-, #Ht2⟩
    (try wp_auto)
    wp_apply (hVD cv t2 DFrac.discard DFrac.discard xc xt) $$ [$Hxc $Ht2] as %b1 -
    cases b1 with
    | false =>
      (try wp_auto)
      wp_apply (hZS _ _) $$ [$Pzap] as %f1 -
      (try wp_auto)
      wp_apply (hStr _) $$ [$Hsp]
      (try wp_auto)
      wp_apply (hZS _ _) $$ [$Pzap] as %f2 -
      (try wp_auto)
      wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field)
      isplitr
      · ipureintro; rfl
      iintro %fsl -
      (try wp_auto)
      wp_apply (hE lg _ _) $$ [$Pzap $Hlg]
      (try wp_auto)
      wp_apply errors.wp_New as %e -
      (try wp_auto)
      iapply HΦ
      iframe Htok
      ileft; ipureintro; rfl
    | true =>
    (try wp_auto)
    wp_apply (hGT d tv true xt hxt) $$ [$Hd] as %t3 ⟨-, #Ht3⟩
    (try wp_auto)
    wp_apply (hVD mv t3 DFrac.discard DFrac.discard xm xt) $$ [$Hxm $Ht3] as %b2 -
    cases b2 with
    | false =>
      (try wp_auto)
      wp_apply (hZS _ _) $$ [$Pzap] as %f1 -
      (try wp_auto)
      wp_apply (hStr _) $$ [$Hsp]
      (try wp_auto)
      wp_apply (hZS _ _) $$ [$Pzap] as %f2 -
      (try wp_auto)
      wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field)
      isplitr
      · ipureintro; rfl
      iintro %fsl -
      (try wp_auto)
      wp_apply (hE lg _ _) $$ [$Pzap $Hlg]
      (try wp_auto)
      wp_apply errors.wp_New as %e -
      (try wp_auto)
      iapply HΦ
      iframe Htok
      ileft; ipureintro; rfl
    | true =>
    (try wp_auto)
    wp_apply (hGT d tv true xt hxt) $$ [$Hd] as %t4 ⟨-, #Ht4⟩
    (try wp_auto)
    iapply HΦ
    iframe Htok
    iright; iexists xt; iframe Ht4; ipureintro; exact hmt

end proof

end EtcdGrove
end Perennial
