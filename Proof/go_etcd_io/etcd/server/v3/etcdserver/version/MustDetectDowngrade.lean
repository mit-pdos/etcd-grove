/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/version/MustDetectDowngrade.lean` (recover-proof,
2026-12-03, `notes/recover-proof.md` R-B4). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.version.MustDetectDowngrade
public import Spec.github_com.Masterminds.semver.v3.New
public import Spec.github_com.Masterminds.semver.v3.Version__Major
public import Spec.github_com.Masterminds.semver.v3.Version__Minor
public import Spec.github_com.Masterminds.semver.v3.Version__LessThan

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

theorem version.MustDetectDowngrade.wp_proof
    (hMaj : semver.Version.Major.spec (GF := GF) (hG := hG))
    (hMin : semver.Version.Minor.spec (GF := GF) (hG := hG))
    (hNew : semver.New.spec (GF := GF) (hG := hG))
    (hLt : semver.Version.LessThan.spec (GF := GF) (hG := hG)) :
    version.MustDetectDowngrade.spec (GF := GF) (hG := hG) := by
  intro lg sv cv xs
  wp_start as ⟨Hsv, Hcv⟩
  ipersist Hsv
  ihave #Hsp : isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 $$ []
  · iPkgInit
  wp_auto
  wp_apply (hMaj sv DFrac.discard xs) $$ [$Hsp $Hsv] as -
  (try wp_auto)
  wp_apply (hMin sv DFrac.discard xs) $$ [$Hsp $Hsv] as -
  (try wp_auto)
  wp_apply (hNew xs.major' xs.minor' (W64 0) go!"" go!"") $$ [$Hsp] as %nv ⟨%Hnv, %orig, #Hnx⟩
  (try wp_auto)
  icases Hcv with (%Hc | ⟨%xc, #Hxc, %Hacc⟩)
  · subst Hc
    (try wp_auto)
    iapply HΦ; ipureintro; trivial
  · ihave %Hcnn := typedPointsto_not_null $$ Hxc
    rw [decide_eq_false Hcnn]
    (try wp_auto)
    wp_apply (hLt nv cv DFrac.discard DFrac.discard _ xc) $$ [$Hsp $Hnx $Hxc] as ⟨-, -⟩
    rw [decide_eq_false (Hacc orig)]
    (try wp_auto)
    iapply HΦ; ipureintro; trivial

end proof

end EtcdGrove
end Perennial
