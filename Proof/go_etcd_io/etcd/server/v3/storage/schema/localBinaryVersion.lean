/-
Proof of `Spec/go_etcd_io/etcd/server/v3/storage/schema/localBinaryVersion.lean` (b1-schema, 2026-12-04). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.localBinaryVersion
public import Spec.github_com.Masterminds.semver.v3.New
public import Spec.github_com.Masterminds.semver.v3.Version__Major
public import Spec.github_com.Masterminds.semver.v3.Version__Minor
public import Spec.github_com.Masterminds.semver.v3.MustParse
public import Proof.github_com.Masterminds.semver.v3.MustParsePure
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.InvRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage go_etcd_io.etcd.server.v3.storage.schema

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

theorem schema.localBinaryVersion.wp_proof
    (hMP : semver.MustParse.spec (GF := GF) (hG := hG))
    (hNew : semver.New.spec (GF := GF) (hG := hG))
    (hMaj : semver.Version.Major.spec (GF := GF) (hG := hG))
    (hMin : semver.Version.Minor.spec (GF := GF) (hG := hG)) :
    schema.localBinaryVersion.spec (GF := GF) (hG := hG) := by
  wp_start
  ihave #Hsp : isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 $$ []
  · iPkgInit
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
  wp_apply (semver.MustParse.valid hMP _ (by decide)) as %v %x ⟨%Hv, #Hx⟩
  (try wp_auto)
  wp_apply hMaj
  (try wp_auto)
  wp_apply hMin
  (try wp_auto)
  wp_apply hNew as %p ⟨%Hp, %o, #Hpx⟩
  (try wp_auto)
  iapply HΦ; itrivial

end proof

end EtcdGrove
end Perennial
