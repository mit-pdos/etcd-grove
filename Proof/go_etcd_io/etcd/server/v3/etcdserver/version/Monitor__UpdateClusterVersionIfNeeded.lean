/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/version/Monitor__UpdateClusterVersionIfNeeded.lean` (#102 item 11, 2026-12-22). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.version.Monitor__UpdateClusterVersionIfNeeded
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.version.Monitor__decideClusterVersion
public import Spec.github_com.Masterminds.semver.v3.New
public import Spec.github_com.Masterminds.semver.v3.Version__Major
public import Spec.github_com.Masterminds.semver.v3.Version__Minor
public import Spec.github_com.Masterminds.semver.v3.Version__String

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

theorem version.Monitor.UpdateClusterVersionIfNeeded.wp_proof
    (hD : version.Monitor.decideClusterVersion.spec (GF := GF) (hG := hG))
    (hNew : semver.New.spec (GF := GF) (hG := hG))
    (hMaj : semver.Version.Major.spec (GF := GF) (hG := hG))
    (hMin : semver.Version.Minor.spec (GF := GF) (hG := hG))
    (hStr : semver.Version.String.spec (GF := GF) (hG := hG)) :
    version.Monitor.UpdateClusterVersionIfNeeded.spec (GF := GF) (hG := hG) := by
  intro Tok m sv
  wp_start as ⟨#Hm, #Hsv, Htok⟩
  ihave #Hsp : isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 $$ []
  · iPkgInit
  ihave #Hm' := Hm
  iunfold version.isMonitor at Hm'
  icases Hm' with ⟨%lg, #Hmf, #Hlg⟩
  iStructNamed Hmf
  ihave #Hsv' := Hsv
  iunfold version.monitorServerOk at Hsv'
  icases Hsv' with ⟨%ty, %v, %hsv, -, -, -, #HUC⟩
  subst hsv
  wp_auto
  wp_apply (hD Tok m _) $$ [$Hm $Hsv $Htok] as %nv %err ⟨Htok, #Hnv⟩
  (try wp_auto)
  icases Hnv with (%hnv | ⟨%x, #Hx, %hx⟩)
  · subst hnv
    (try wp_auto)
    iapply HΦ; iexact Htok
  ihave %hnn := typedPointsto_not_null $$ Hx
  rw [decide_eq_false hnn]
  (try wp_auto)
  wp_apply (hMaj nv DFrac.discard x) $$ [$Hsp $Hx] as -
  (try wp_auto)
  wp_apply (hMin nv DFrac.discard x) $$ [$Hsp $Hx] as -
  (try wp_auto)
  wp_apply (hNew x.major' x.minor' (W64 0) go!"" go!"") $$ [$Hsp] as %w ⟨-, %orig, #Hw⟩
  (try wp_auto)
  wp_apply (hStr w DFrac.discard _) $$ [$Hsp $Hw] as -
  (try wp_auto)
  have hren := version.render_mm0 hx orig
  simp only [version.mm0] at hren
  ihave #HUC' := HUC $$ %_ %hren
  wp_apply HUC' $$ Htok as Htok
  (try wp_auto)
  iapply HΦ; iexact Htok

end proof

end EtcdGrove
end Perennial
