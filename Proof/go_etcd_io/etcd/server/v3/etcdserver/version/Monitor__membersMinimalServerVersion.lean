/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/version/Monitor__membersMinimalServerVersion.lean` (#102 item 11, 2026-12-22). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.version.Monitor__membersMinimalServerVersion
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.version.parseServerVersion
public import Spec.github_com.Masterminds.semver.v3.MustParse
public import Proof.github_com.Masterminds.semver.v3.MustParsePure
public import Spec.github_com.Masterminds.semver.v3.Version__LessThan
public import Spec.github_com.Masterminds.semver.v3.Version__String
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Warn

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

theorem version.Monitor.membersMinimalServerVersion.wp_proof
    (hPS : version.parseServerVersion.spec (GF := GF) (hG := hG))
    (hMP : semver.MustParse.spec (GF := GF) (hG := hG))
    (hLt : semver.Version.LessThan.spec (GF := GF) (hG := hG))
    (hStr : semver.Version.String.spec (GF := GF) (hG := hG))
    (hZS : zap.String.spec (GF := GF) (hG := hG))
    (hZE : zap.Error.spec (GF := GF) (hG := hG))
    (hW : zap.Logger.Warn.spec (GF := GF) (hG := hG)) :
    version.Monitor.membersMinimalServerVersion.spec (GF := GF) (hG := hG) := by
  intro Tok m sv
  wp_start as ⟨#Hm, #Hsv, Htok⟩
  ihave #Hsp : isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 $$ []
  · iPkgInit
  ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  iunfold version.isMonitor at Hm
  icases Hm with ⟨%lg, #Hm, #Hlg⟩
  iunfold version.monitorServerOk at Hsv
  icases Hsv with ⟨%ty, %v, %hsv, -, -, #HGM, -⟩
  subst hsv
  iStructNamed Hm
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
  icases Hvi with ⟨#HVer, -⟩
  wp_auto
  wp_apply HGM $$ Htok as %mp ⟨Htok, %M, HM, #HMs⟩
  (try wp_auto)
  wp_apply (semver.MustParse.valid hMP _ (by decide)) as %lv %xl ⟨%hlv, #Hlv⟩
  (try wp_auto)
  wp_func_lits
  wp_bind (App (App (Val (map.forRange _ _)) _) _)
  iapply (wp_map_for_range (K := GoString) (V := Loc) (fun _ _ => iprop(
      ∃ (minv r vp : Loc) (md : GoString),
      "ver" ∷ ver_ptr ↦ vp ∗ "mid" ∷ mid_ptr ↦ md ∗
      "minV" ∷ minV_ptr ↦ minv ∗ "lv" ∷ lv_ptr ↦ lv ∗ "m" ∷ m_ptr ↦ m ∗ "res0" ∷ «$res0_ptr» ↦ r ∗
      "Htok" ∷ Tok ∗ "HΦ" ∷ (∀ (v : Loc), (Tok ∗ (⌜v = null⌝ ∨ ∃ x : github_com.Masterminds.semver.v3.Version,
        v ↦□ x ∗ ⌜version.mmAtMost x⌝)) -∗ Φ #v) ∗
      "#Hmin" ∷ (⌜minv = null⌝ ∨ ∃ x : github_com.Masterminds.semver.v3.Version,
        minv ↦□ x ∗ ⌜version.mmAtMost x⌝))) _ _ _ mp M (DFrac.own 1)) $$ HM
  iintro %keys -
  isplitl [minV lv m «$res0» Htok HΦ ver mid]
  · iexists null, _, _, _
    iframe
    ileft; ipureintro; rfl
  isplitr
  · imodintro
    iintro %i %key %p ⟨%Hkey, %Hp⟩ HP
    iNamed HP
    ihave #Hpv := (BigSepM.bigSepM_lookup (Φ := fun _ p => iprop(⌜p = null⌝ ∨
      ∃ ver : go_etcd_io.etcd.api.v3.version.Versions, p ↦□ ver ∗ ⌜version.serverStrOk ver.Server'⌝)) Hp) $$ HMs
    (try wp_auto)
    icases Hpv with (%hp | ⟨%ver, #Hver, %hver⟩)
    · subst hp
      (try wp_auto)
      unfold forMapPostcondition
      iright; iright; iright; ileft
      iexists _
      isplitr
      · ipureintro; rfl
      iintro -
      (try wp_auto)
      iapply HΦ
      iframe Htok
      ileft; ipureintro; rfl
    ihave %hpnn := typedPointsto_not_null $$ Hver
    rw [decide_eq_false hpnn]
    iStructNamed Hver
    (try wp_auto)
    wp_apply (hPS _) as %v %err Hr
    icases Hr with (⟨⟨%hv, %herr⟩, %x, #Hx, %hx⟩ | ⟨%hn, %hv, %herr⟩)
    rotate_left
    · subst hv
      cases err with
      | nil => exact absurd rfl herr
      | ok e =>
      (try wp_auto)
      wp_apply (hZS _ _) $$ [$Pzap] as %f1 -
      (try wp_auto)
      wp_apply (hZS _ _) $$ [$Pzap] as %f2 -
      (try wp_auto)
      wp_apply (hZE _) $$ [$Pzap] as %f3 -
      (try wp_auto)
      wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field)
      isplitr
      · ipureintro; rfl
      iintro %fsl -
      (try wp_auto)
      wp_apply (hW lg _ _) $$ [$Pzap $Hlg]
      (try wp_auto)
      unfold forMapPostcondition
      iright; iright; iright; ileft
      iexists _
      isplitr
      · ipureintro; rfl
      iintro -
      (try wp_auto)
      iapply HΦ
      iframe Htok
      ileft; ipureintro; rfl
    subst herr
    have hmm := hver x hx
    (try wp_auto)
    wp_apply (hLt lv v DFrac.discard DFrac.discard xl x) $$ [$Hsp $Hlv $Hx] as ⟨-, -⟩
    -- the minimum, after the log line for a higher version
    by_cases hlt : semver.lessThan xl x
    · rw [decide_eq_true hlt]
      (try wp_auto)
      wp_apply (hStr xl) $$ [$Hsp]
      (try wp_auto)
      wp_apply (hZS _ _) $$ [$Pzap] as %f1 -
      (try wp_auto)
      wp_apply (hZS _ _) $$ [$Pzap] as %f2 -
      (try wp_auto)
      wp_apply (hZS _ _) $$ [$Pzap] as %f3 -
      (try wp_auto)
      wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field)
      isplitr
      · ipureintro; rfl
      iintro %fsl -
      (try wp_auto)
      wp_apply (hW lg _ _) $$ [$Pzap $Hlg]
      (try wp_auto)
      icases Hmin with (%hmn | ⟨%xm, #Hxm, %hxm⟩)
      · subst hmn
        (try wp_auto)
        unfold forMapPostcondition
        iright; ileft
        isplitr
        · ipureintro; rfl
        iexists _, _, _, _
        iframe
        iright; iexists x; iframe Hx; ipureintro; exact hmm
      · ihave %hmnn := typedPointsto_not_null $$ Hxm
        rw [decide_eq_false hmnn]
        (try wp_auto)
        wp_apply (hLt v minv DFrac.discard DFrac.discard x xm) $$ [$Hsp $Hx $Hxm] as ⟨-, -⟩
        wp_if_destruct
        all_goals (
          (try wp_auto)
          unfold forMapPostcondition
          iright; ileft
          isplitr
          · ipureintro; rfl
          iexists _, _, _, _
          iframe
          iright; iexists _; first
            | (iframe Hx; ipureintro; exact hmm)
            | (iframe Hxm; ipureintro; exact hxm))
    · rw [decide_eq_false hlt]
      (try wp_auto)
      icases Hmin with (%hmn | ⟨%xm, #Hxm, %hxm⟩)
      · subst hmn
        (try wp_auto)
        unfold forMapPostcondition
        iright; ileft
        isplitr
        · ipureintro; rfl
        iexists _, _, _, _
        iframe
        iright; iexists x; iframe Hx; ipureintro; exact hmm
      · ihave %hmnn := typedPointsto_not_null $$ Hxm
        rw [decide_eq_false hmnn]
        (try wp_auto)
        wp_apply (hLt v minv DFrac.discard DFrac.discard x xm) $$ [$Hsp $Hx $Hxm] as ⟨-, -⟩
        wp_if_destruct
        all_goals (
          (try wp_auto)
          unfold forMapPostcondition
          iright; ileft
          isplitr
          · ipureintro; rfl
          iexists _, _, _, _
          iframe
          iright; iexists _; first
            | (iframe Hx; ipureintro; exact hmm)
            | (iframe Hxm; ipureintro; exact hxm))
  · iintro HP -
    iNamed HP
    (try wp_auto)
    iapply HΦ
    iframe Htok Hmin

end proof

end EtcdGrove
end Perennial
