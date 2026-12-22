/-
Proof of the spec of the same name. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.apply.applierV3backend__ClusterVersionSet
public import Spec.github_com.Masterminds.semver.v3.MustParse
public import Spec.github_com.Masterminds.semver.v3.Version__LessThan
public import Spec.github_com.Masterminds.semver.v3.Version__String
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Logger__Info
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


theorem apply.applierV3backend.ClusterVersionSet.wp_proof
    (hMP : semver.MustParse.spec (GF := GF) (hG := hG))
    (hLT : semver.Version.LessThan.spec (GF := GF) (hG := hG))
    (hVS : semver.Version.String.spec (GF := GF) (hG := hG))
    (hZS : zap.String.spec (GF := GF) (hG := hG))
    (hInfo : zap.Logger.Info.spec (GF := GF) (hG := hG)) :
    apply.applierV3backend.ClusterVersionSet.spec (GF := GF) (hG := hG) := by
  intro E Ch p r v3 log Pre Q Post ver rs info
  wp_start as ⟨#Hb, #Hr, %Hvalid, Hpre, HFSt, HRO⟩
  icases apply.mPreV_split $$ Hpre with ⟨%cr, %B, Hsw, Hcs, Hwt, Hrt, Htie, Hres, Hkv⟩
  iunfold apply.backendIs at Hb
  icases Hb with ⟨%opts, #Hopts, #Hok⟩
  iunfold apply.backendOptsOk at Hok
  icases Hok with ⟨#Hlg, -, -, -, -, -, -, #Hc, -, #Hss, -⟩
  ihave %Hlgn := zapLoggerOk_ne_null _ $$ Hlg
  iunfold apply.isCluster at Hc
  icases Hc with ⟨%Hcnn, #HVer, -, #HSV, -⟩
  iunfold apply.isSnapshotServer at Hss
  icases Hss with ⟨%si, %Hsi, #HFS⟩
  iunfold apply.clusterVersionSetIs at Hr
  icases Hr with ⟨%Hrnn, #Hver⟩
  iStructNamed Hopts
  wp_auto
  wp_apply HVer as %prev Hpv
  wp_apply hMP as %rv Hrv
  icases Hrv with (⟨%nv, %nx, %Hnv, #Hnx, %Hsv⟩ | %Hn)
  rotate_left
  · exact absurd Hvalid.1 (apply.not_semverValid_of_parse Hn.1)
  obtain ⟨rfl, Hnv⟩ := Hnv
  wp_auto
  ihave #Hpmb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  ihave #Hpapi : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api $$ []
  · iPkgInit
  -- (I-L; D67 lead 24) the environment's close at `E.PrB` (`clusterClV`), as the row takes it
  ihave Hcs := apply.cPreC_clusterClV_ver _ _ _ _ _ _ _ _ _ _ _ $$ Hcs
  wp_apply HSV $$ %nv %nx %ver [$Hpmb $Hpapi $Hcs $Hwt $Hrt $Htie $Hnx $HRO] as ⟨HPP, Hrt, Htie, HRO⟩
  · isplitr
    · ipureintro; exact Hnv
    isplitr
    · ipureintro; exact Hsv
    isplitr
    · ipureintro; exact Hvalid.2.1
    ipureintro; exact Hvalid.2.2
  wp_if_destruct
  · -- no previous version
    iapply HΦ
    iframe HRO HFSt
    iapply (apply.mPostV_of _ _ _ _ _ _ _ _ B cr)
    iframe
  have Hprev : prev ≠ null := Hif
  icases Hpv with (%Hpn | ⟨%px, #Hpx⟩)
  · exact absurd Hpn Hprev
  wp_apply hLT nv prev DFrac.discard DFrac.discard nx px $$ [] as -
  · iframe #
  wp_if_destruct
  rotate_left
  · -- not a downgrade
    iapply HΦ
    iframe HRO HFSt
    iapply (apply.mPostV_of _ _ _ _ _ _ _ _ B cr)
    iframe
  -- a downgrade: logged, a snapshot forced
  wp_if_destruct
  · exact absurd Hif Hlgn
  wp_apply hVS prev DFrac.discard px $$ [] as -
  · iframe #
  wp_apply hZS as %f1 -
  wp_apply hVS nv DFrac.discard nx $$ [] as -
  · iframe #
  wp_apply hZS as %f2 -
  wp_apply wp_slice_literal (l := [f1, f2])
  isplitr
  · ipureintro; rfl
  iintro %fsl -
  wp_auto
  wp_apply hInfo
  · iexact Hlg
  rw [Hsi]
  wp_pures
  wp_bind (App (Val #(methods si.ty go!"ForceSnapshot" si.v)) (Val #()))
  iapply HFS $$ HFSt
  inext
  iintro HFSt
  (try wp_auto)
  iapply HΦ
  iframe HRO HFSt
  iapply (apply.mPostV_of _ _ _ _ _ _ _ _ B cr)
  iframe

end proof

end EtcdGrove
end Perennial
