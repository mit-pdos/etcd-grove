/-
The proof of `version.VersionForPeer` (added by etcd-io/etcd#22261, pr-nocrash 2026-11-27), over
`semver.Version.LessThan`'s and `strings.TrimPrefix`'s specs. Lean-first.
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

theorem version.VersionForPeer.wp_proof
    (wp_LessThan : semver.Version.LessThan.spec (GF := GF) (hG := hG))
    (wp_TrimPrefix : strings.TrimPrefix.spec (GF := GF) (hG := hG)) :
    version.VersionForPeer.spec (GF := GF) (hG := hG) := by
  intro p
  wp_start as Hp
  ihave #Hvi : iprop(globalAddr go_etcd_io.etcd.api.v3.version.Version ↦□ go!"3.8.0-alpha.0" ∗
      (∃ v : github_com.Masterminds.semver.v3.Version,
        globalAddr go_etcd_io.etcd.api.v3.version.V3_6 ↦□ v) ∗
      globalAddr go_etcd_io.etcd.api.v3.version.MinClusterVersion ↦□ go!"3.0.0" ∗
      (∃ v7 v8 : github_com.Masterminds.semver.v3.Version,
        globalAddr go_etcd_io.etcd.api.v3.version.V3_7 ↦□ v7 ∗
        globalAddr go_etcd_io.etcd.api.v3.version.V3_8 ↦□ v8)) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hvi with ⟨#HVer, -, -, %v7, %v8, -, #HV8⟩
  ihave #Hsp : isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 $$ []
  · iPkgInit
  ihave #Hstr : isPkgInit (PROP := IProp GF) pkg_id.strings $$ []
  · iPkgInit
  -- `Version` has no leading `v`: stripping it is the identity
  have Htrim : _root_.Perennial.strings.trimPrefix go!"3.8.0-alpha.0" go!"v" = go!"3.8.0-alpha.0" := by decide
  (try wp_auto)
  by_cases hpn : p = null
  · -- an unknown peer: the stripped version
    subst hpn
    (try wp_auto)
    wp_apply wp_TrimPrefix
    rw [Htrim]
    (try wp_auto)
    iapply HΦ
    itrivial
  · icases Hp with (%Hpn | ⟨%x, #Hx⟩)
    · exact absurd Hpn hpn
    rw [_root_.decide_eq_false hpn]
    (try wp_auto)
    wp_apply wp_LessThan p (globalAddr go_etcd_io.etcd.api.v3.version.V3_8) DFrac.discard
      DFrac.discard x v8 $$ [] as -
    · iframe #
    cases decide (semver.lessThan x v8)
    · -- a peer at v3.8 or later: `Version`
      (try wp_auto)
      iapply HΦ
      itrivial
    · -- an older peer: the stripped version
      (try wp_auto)
      wp_apply wp_TrimPrefix
      rw [Htrim]
      (try wp_auto)
      iapply HΦ
      itrivial

end proof

end EtcdGrove
end Perennial
