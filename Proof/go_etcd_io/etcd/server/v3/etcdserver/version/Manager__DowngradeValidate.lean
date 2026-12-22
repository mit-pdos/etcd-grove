/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/version/Manager__DowngradeValidate.lean` (#102 item 10, 2026-12-22). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.version.Manager__DowngradeValidate
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Init
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.version.allowedDowngradeVersion
public import Spec.github_com.Masterminds.semver.v3.Version__Equal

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

theorem version.Manager.DowngradeValidate.wp_proof
    (hA : version.allowedDowngradeVersion.spec (GF := GF) (hG := hG))
    (hEq : semver.Version.Equal.spec (GF := GF) (hG := hG)) :
    version.Manager.DowngradeValidate.spec (GF := GF) (hG := hG) := by
  intro Tok ctx CV DG En Cn m sv t x
  wp_start as ⟨#Hm, #Hsv, Htok, #Ht⟩
  ihave #Hsp : isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 $$ []
  · iPkgInit
  ihave #Pv : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.version $$ []
  · iPkgInit
  ihave #HVer : (EtcdGrove.errorsNewVars go_etcd_io.etcd.server.v3.etcdserver.version.versionErrMsgs : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pv
  ihave #NInv := EtcdGrove.errorsNewVars_mem (X := go_etcd_io.etcd.server.v3.etcdserver.version.ErrInvalidDowngradeTargetVersion)
    (m := go!"etcdserver: invalid downgrade target version")
    (by simp [go_etcd_io.etcd.server.v3.etcdserver.version.versionErrMsgs]) $$ HVer
  ihave #LInv := EtcdGrove.errVarLeaf_of_newVar _ _ $$ NInv
  ihave ⟨%eInv, #HeInv, #HaInv⟩ := errVarLeaf_get _ $$ LInv
  ihave #NProg := EtcdGrove.errorsNewVars_mem (X := go_etcd_io.etcd.server.v3.etcdserver.version.ErrDowngradeInProcess)
    (m := go!"etcdserver: cluster has a downgrade job in progress")
    (by simp [go_etcd_io.etcd.server.v3.etcdserver.version.versionErrMsgs]) $$ HVer
  ihave #LProg := EtcdGrove.errVarLeaf_of_newVar _ _ $$ NProg
  ihave ⟨%eProg, #HeProg, #HaProg⟩ := errVarLeaf_get _ $$ LProg
  ihave #Pe : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
  · iPkgInit
  ihave Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Pe
  icases Hei with ⟨-, #HEv, -⟩
  ihave #NCV := EtcdGrove.errorsNewVars_mem (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrClusterVersionUnavailable)
    (m := go!"etcdserver: cluster version not found during downgrade")
    (by simp [go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs]) $$ HEv
  ihave #LCV := EtcdGrove.errVarLeaf_of_newVar _ _ $$ NCV
  ihave ⟨%eCV, #HeCV, #HaCV⟩ := errVarLeaf_get _ $$ LCV
  ihave #Hm' := Hm
  iunfold version.isManager at Hm'
  icases Hm' with ⟨%lg, #Hmf⟩
  iStructNamed Hmf
  ihave #Hsv' := Hsv
  iunfold version.managerServerOk at Hsv'
  icases Hsv' with ⟨%ty, %v, %hsv, #HLR, #HCV, #HDI, #HEn, #HCn⟩
  subst hsv
  wp_auto
  wp_apply HLR $$ Htok as %err0 ⟨Htok, #Hae0⟩
  (try wp_auto)
  cases err0 with
  | ok e0 =>
    (try wp_auto)
    iapply HΦ
    iframe Htok Hae0
    ipureintro
    nofun
  | nil =>
    (try wp_auto)
    wp_apply HCV $$ Htok as %cv ⟨Htok, #Hcv⟩
    (try wp_auto)
    icases Hcv with (%hcv | ⟨%xc, #Hxc, %hCV⟩)
    · subst hcv
      (try wp_auto)
      iapply HΦ
      iframe Htok
      iframe #
      ipureintro
      nofun
    ihave %hcn := typedPointsto_not_null $$ Hxc
    rw [decide_eq_false hcn]
    (try wp_auto)
    wp_apply (hA cv DFrac.discard xc) $$ [$Pv $Hxc] as %w ⟨-, -, %orig, #Hw⟩
    (try wp_auto)
    ihave %hself : ⌜t = w → version.allowedFrom xc x⌝ $$ []
    · by_cases htw : t = w
      · subst htw
        ihave %hx := typedPointsto_agree_wand _ _ _ _ _ $$ Ht Hw
        ipureintro
        intro _
        rw [hx]
        exact (version.allowedFrom_iff _ _ _ _).2 ⟨rfl, rfl⟩
      · ipureintro
        exact fun h => absurd h htw
    wp_apply (hEq t w DFrac.discard DFrac.discard x _) $$ [$Hsp $Ht $Hw] as %b ⟨%hb, -, -⟩
    (try wp_auto)
    have hall : b = true → version.allowedFrom xc x := by
      intro hbt
      by_cases htw : t = w
      · exact hself htw
      · have := hb htw
        rw [hbt] at this
        have h2 := of_decide_eq_true this.symm
        exact h2
    cases b with
    | false =>
      (try wp_auto)
      iapply HΦ
      iframe Htok
      iframe #
      ipureintro
      nofun
    | true =>
      (try wp_auto)
      wp_apply HDI $$ Htok as %d ⟨Htok, %tv, %en, #Hd, %hDG⟩
      (try wp_auto)
      ihave %hdn := typedPointsto_not_null $$ Hd
      rw [decide_eq_false hdn]
      iStructNamed Hd
      (try wp_auto)
      cases en with
      | true =>
        (try wp_auto)
        iapply HΦ
        iframe Htok
        iframe #
        ipureintro
        nofun
      | false =>
        (try wp_auto)
        iapply HΦ
        iframe Htok
        isplitl
        · iapply applyErrIs_nil
        ipureintro
        exact fun _ => ⟨⟨xc, hCV, hall rfl⟩, hDG⟩

end proof

end EtcdGrove
end Perennial
