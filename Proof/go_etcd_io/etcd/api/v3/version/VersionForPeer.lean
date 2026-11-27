/-
The proof of `version.VersionForPeer` (etcd-io/etcd#20915), over `semver.Version.LessThan`'s spec
and Perennial's `strings.TrimPrefix`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.version.VersionForPeer
public import Spec.github_com.Masterminds.semver.v3.Version__LessThan
public import Perennial.Spec.strings.TrimPrefix

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.version.Assumptions]

/-- `Version` has no `v` prefix. -/
theorem version_trimPrefix_v :
    _root_.Perennial.strings.trimPrefix go!"3.8.0-alpha.0" go!"v" = go!"3.8.0-alpha.0" := by
  decide

theorem version.VersionForPeer.wp_proof
    (wp_LessThan : semver.Version.LessThan.spec (GF := GF) (hG := hG))
    (wp_TrimPrefix : _root_.Perennial.strings.TrimPrefix.spec (GF := GF) (hG := hG)) :
    version.VersionForPeer.spec (GF := GF) (hG := hG) := by
  intro p
  wp_start as Hp
  ihave #Hsv : isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 $$ []
  · iPkgInit
  ihave #Hstr : isPkgInit (PROP := IProp GF) pkg_id.strings $$ []
  · iPkgInit
  ihave #Hvi : iprop(globalAddr go_etcd_io.etcd.api.v3.version.Version ↦□ go!"3.8.0-alpha.0" ∗
      (∃ v : github_com.Masterminds.semver.v3.Version,
        globalAddr go_etcd_io.etcd.api.v3.version.V3_6 ↦□ v) ∗
      globalAddr go_etcd_io.etcd.api.v3.version.MinClusterVersion ↦□ go!"3.0.0" ∗
      (∃ v7 v8 : github_com.Masterminds.semver.v3.Version,
        globalAddr go_etcd_io.etcd.api.v3.version.V3_7 ↦□ v7 ∗
        globalAddr go_etcd_io.etcd.api.v3.version.V3_8 ↦□ v8)) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hvi with ⟨#HVer, -, -, ⟨%v7, %v8, -, #HV8⟩⟩
  wp_auto
  icases Hp with (%Hnull | ⟨%x, #Hx⟩)
  · subst Hnull
    wp_auto
    wp_apply wp_TrimPrefix
    rw [version_trimPrefix_v]
    iapply HΦ
    itrivial
  · wp_if_destruct
    · wp_apply wp_TrimPrefix
      rw [version_trimPrefix_v]
      iapply HΦ
      itrivial
    · wp_apply wp_LessThan p _ DFrac.discard DFrac.discard x v8 $$ [] as -
      · iframe #
      wp_if_destruct
      · wp_apply wp_TrimPrefix
        rw [version_trimPrefix_v]
        iapply HΦ
        itrivial
      · iapply HΦ
        itrivial

end proof

end EtcdGrove
end Perennial
